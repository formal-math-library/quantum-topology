/-
Dual surgeries of two fillings of a homology sphere with isometric forms.
-/
import Canon.Lemmas.SimplyConnectedFour.Proofs.Isometry.RelativeSystems
import Canon.Lemmas.SimplyConnectedFour.Proofs.Relative.CapBall
import Canon.Lemmas.SimplyConnectedFour.Proofs.Relative.CylinderCut
import Canon.Lemmas.SimplyConnectedFour.Proofs.Relative.CylinderSystems
import Canon.Lemmas.SimplyConnectedFour.Proofs.Relative.SphereExtension
import Canon.Lemmas.SimplyConnectedFour.Proofs.Relative.TripleForms

/-!
# Dual surgeries of two fillings

Two simply connected fillings of an integral homology sphere with isometric forms have surgeries
to one simply connected filling with dual classes of spheres.  Both are first surgered in a
collar, which passes through a three-sphere and reduces the question to fillings of the sphere;
the classes of the collar are fixed by the isometry.

## Main results

* `SimplyConnectedFour.exists_pieceIsometry`: the isometry on the fillings of the sphere.
* `SimplyConnectedFour.exists_relativeSystems`: the surgeries.
-/

open Set Function Canon
open BordismB (glue glueInl glueInr isGluing_glue)
open HandleCalculus.Wall
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

/-- The two-sphere. -/
private abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
/-- Four-space. -/
private abbrev R4 : Type := EuclideanSpace ℝ (Fin 4)
/-- The empty three-manifold. -/
private abbrev E3 : BordismB.ClosedOrientedManifold 3 :=
  BordismB.ClosedOrientedManifold.empty 3
/-- The three-sphere as an end. -/
private abbrev B3 : BordismB.ClosedOrientedManifold 3 :=
  BordismB.ClosedOrientedManifold.sphere 3

variable {N : BordismB.ClosedOrientedManifold 3}

/-- **The isometry on the enlarged fillings.**  An isometry of the forms of two fillings extends
over one connected piece glued to both, fixing the classes of the piece. -/
theorem exists_pieceIsometry [ConnectedSpace N.carrier]
    (hN : Manifold3.IsIntegralHomologySphere (𝓡 3) N.carrier) {W W₂ : BordismB E3 N}
    [ConnectedSpace W.carrier] [ConnectedSpace W₂.carrier] (P₁ : BordismB N B3)
    [SimplyConnectedSpace (glue W P₁).carrier] [SimplyConnectedSpace (glue W₂ P₁).carrier]
    {P : LinearMap.BilinForm ℤ (H₂ W.carrier)}
    (hP : Manifold.IsHomologyIntersectionForm W.orientation P)
    {P₂ : LinearMap.BilinForm ℤ (H₂ W₂.carrier)}
    (hP₂ : Manifold.IsHomologyIntersectionForm W₂.orientation P₂)
    (φ : H₂ W.carrier ≃ₗ[ℤ] H₂ W₂.carrier) (hφ : ∀ x y, P₂ (φ x) (φ y) = P x y) :
    ∃ (R : LinearMap.BilinForm ℤ (H₂ (glue W P₁).carrier))
      (R₂ : LinearMap.BilinForm ℤ (H₂ (glue W₂ P₁).carrier))
      (ψ : H₂ (glue W P₁).carrier ≃ₗ[ℤ] H₂ (glue W₂ P₁).carrier),
      Manifold.IsHomologyIntersectionForm (glue W P₁).orientation R ∧
      Manifold.IsHomologyIntersectionForm (glue W₂ P₁).orientation R₂ ∧
      (∀ x y, R₂ (ψ x) (ψ y) = R x y) ∧
      ∀ q, ψ (push₂ (inrMap W P₁) q) = push₂ (inrMap W₂ P₁) q := by
  have hS := HomologySphere.isIntegralHomologySphere_unitSphere
  have : ConnectedSpace (B3).carrier := BordismB.connectedSpace_sphere_carrier 2
  obtain ⟨D, hDc, -, ⟨eD⟩⟩ := exists_capBall
  have := Metric.contractibleSpace_closedBall (x := (0 : R4)) zero_le_one
  have : ContractibleSpace D.carrier := eD.contractibleSpace
  have := simplyConnectedSpace_glue (glue W P₁) D
  have := simplyConnectedSpace_glue (glue W₂ P₁) D
  obtain ⟨Q, hQ, -⟩ := existsUnique_form (glue (glue W P₁) D).orientation
  obtain ⟨Q₂, hQ₂, -⟩ := existsUnique_form (glue (glue W₂ P₁) D).orientation
  obtain ⟨R, -, hR, -, -, -, hRQ, -, -⟩ := glue_forms (glue W P₁) D hS hQ
  obtain ⟨R₂, -, hR₂, -, -, -, hR₂Q, -, -⟩ := glue_forms (glue W₂ P₁) D hS hQ₂
  obtain ⟨P', T, -, hPu, hT, -, hPT⟩ := triple_forms W P₁ D hN hQ
  obtain ⟨P₂', T₂, -, hP₂u, -, hT₂u, hP₂T⟩ := triple_forms W₂ P₁ D hN hQ₂
  obtain rfl : P = P' := hPu P hP
  obtain rfl : P₂ = P₂' := hP₂u P₂ hP₂
  obtain rfl : T = T₂ := hT₂u T hT
  have h1 := hN.2.2.2.2.2
  have h2 := Forms.subsingleton_H₂_of_homologySphere hN N.orientation
  let e : (H₂ W.carrier × H₂ P₁.carrier) ≃+ H₂ (glue W P₁).carrier := AddEquiv.ofBijective
    ((push₂ (inlMap W P₁)).toAddMonoidHom.coprod (push₂ (inrMap W P₁)).toAddMonoidHom)
    (bijective_glue W P₁ h1 h2)
  let e₂ : (H₂ W₂.carrier × H₂ P₁.carrier) ≃+ H₂ (glue W₂ P₁).carrier := AddEquiv.ofBijective
    ((push₂ (inlMap W₂ P₁)).toAddMonoidHom.coprod (push₂ (inrMap W₂ P₁)).toAddMonoidHom)
    (bijective_glue W₂ P₁ h1 h2)
  refine ⟨R, R₂,
    (e.symm.trans ((φ.toAddEquiv.prodCongr (AddEquiv.refl _)).trans e₂)).toIntLinearEquiv, hR, hR₂,
    fun x y => ?_, fun q => ?_⟩
  · obtain ⟨⟨w, p⟩, rfl⟩ := e.surjective x
    obtain ⟨⟨w', p'⟩, rfl⟩ := e.surjective y
    simp only [AddEquiv.coe_toIntLinearEquiv, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
    rw [← hR₂Q, ← hRQ]
    refine ((hP₂T (φ w) p (φ w') p').trans ?_).trans (hPT w p w' p').symm
    rw [hφ]
  · have he : e (0, q) = push₂ (inrMap W P₁) q :=
      (congrArg (· + push₂ (inrMap W P₁) q) (map_zero (push₂ (inlMap W P₁)))).trans (zero_add _)
    rw [← he]
    simp only [AddEquiv.coe_toIntLinearEquiv, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
    refine Eq.trans (congrArg (fun w => e₂ (w, q)) (map_zero φ)) ?_
    exact (congrArg (· + push₂ (inrMap W₂ P₁) q)
      (map_zero (push₂ (inlMap W₂ P₁)))).trans (zero_add _)

/-- **Dual surgeries of two fillings.**  Two simply connected fillings of an integral homology
sphere with isometric forms have surgeries to one simply connected filling whose spheres pair to
the identity matrix in every simply connected cap. -/
theorem exists_relativeSystems [ConnectedSpace N.carrier]
    (hN : Manifold3.IsIntegralHomologySphere (𝓡 3) N.carrier) {W W₂ : BordismB E3 N}
    [SimplyConnectedSpace W.carrier] [SimplyConnectedSpace W₂.carrier]
    {P : LinearMap.BilinForm ℤ (H₂ W.carrier)}
    (hP : Manifold.IsHomologyIntersectionForm W.orientation P)
    {P₂ : LinearMap.BilinForm ℤ (H₂ W₂.carrier)}
    (hP₂ : Manifold.IsHomologyIntersectionForm W₂.orientation P₂)
    (φ : H₂ W.carrier ≃ₗ[ℤ] H₂ W₂.carrier) (hφ : ∀ x y, P₂ (φ x) (φ y) = P x y) :
    ∃ (n : ℕ) (M : BordismB E3 N) (_ : SimplyConnectedSpace M.carrier)
      (U : Fin n → CircleModel → W.carrier) (G : Fin n → SphereModel → M.carrier)
      (K : W.carrier → M.carrier) (U' : Fin n → CircleModel → W₂.carrier)
      (G' : Fin n → SphereModel → M.carrier) (K' : W₂.carrier → M.carrier)
      (h : IsSurgerySystem W M U G K) (h' : IsSurgerySystem W₂ M U' G' K'),
      ∀ (C : BordismB N E3) [SimplyConnectedSpace C.carrier]
        (Q : LinearMap.BilinForm ℤ (H₂ (glue M C).carrier)),
        Manifold.IsHomologyIntersectionForm (glue M C).orientation Q →
        ∀ γ : H₂ S2, (∀ y, ∃ m : ℤ, y = m • γ) →
        ∀ i l, Q (push₂ (inlMap M C) (coreClass γ (h.sphereTube i)))
          (push₂ (inlMap M C) (coreClass γ (h'.sphereTube l))) = if i = l then 1 else 0 := by
  obtain ⟨k, Pc, P₁, Pt, U₀, G₀, K₀, hS, hcut, hP₁c, hPtc, hgood⟩ := exists_cylinderCut hN
  obtain ⟨χ, hχ, hχin, hχout⟩ := BordismB.exists_boundary_fix hcut.symm
  obtain ⟨hX, hXP, Ua, Ga, Ka, -, -, -, ha, -, hclass, -⟩ :=
    exists_systems_through_sphere (W := W) hS χ hχ hχin hχout @hgood
  obtain ⟨hX', hXP', Ua', Ga', Ka', Ub', Gb', Kb', ha', hb', hclass', hdual'⟩ :=
    exists_systems_through_sphere (W := W₂) hS χ hχ hχin hχout @hgood
  obtain ⟨R, R₂, ψ, hR, hR₂, hψ, hψq⟩ := exists_pieceIsometry hN P₁ hP hP₂ φ hφ
  obtain ⟨i, hi, hav⟩ := exists_isBall_avoiding (glue W P₁) Pt ha.sphereTube ha.disjoint_spheres
  obtain ⟨i', hi', hav'⟩ :=
    exists_isBall_avoiding (glue W₂ P₁) Pt hb'.sphereTube hb'.disjoint_spheres
  obtain ⟨n, M₁, hM₁, V, F, J, V', F', J', hV, hV', kM, kM', hVi, hV'i, hk, hk', hpair⟩ :=
    exists_dualSystems_relative hR hR₂ ψ hψ hi hi'
  obtain ⟨U, G, K, h, hold, hnew⟩ := ha.exists_extend hV hi hav hVi kM hk
  obtain ⟨U', G', K', h', hold', hnew'⟩ := hb'.exists_extend hV' hi' hav' hV'i kM' hk'
  have hMsc := h.simplyConnectedSpace
  refine ⟨k + n, glue M₁ Pt, hMsc, U, G, K, U', G', K', h, h', fun C _ Q hQ γ hγ => ?_⟩
  have hS3 := HomologySphere.isIntegralHomologySphere_unitSphere
  have : ConnectedSpace (B3).carrier := BordismB.connectedSpace_sphere_carrier 2
  have := simplyConnectedSpace_glue (glue M₁ Pt) C
  have := simplyConnectedSpace_glue (glue (glue W₂ P₁) Pt) C
  obtain ⟨Q', hQ', -⟩ := existsUnique_form (glue (glue (glue W₂ P₁) Pt) C).orientation
  obtain ⟨R₁, T, hR₁, -, hT, -, hQT⟩ := triple_forms M₁ Pt C hS3 hQ
  obtain ⟨R₂', T', -, hR₂u, -, hTu, hQT'⟩ := triple_forms (glue W₂ P₁) Pt C hS3 hQ'
  obtain rfl : R₂ = R₂' := hR₂u R₂ hR₂
  obtain rfl : T = T' := hTu T hT
  obtain ⟨hdd, hkk, hk0, h0k⟩ := hpair R₁ hR₁ γ hγ
  -- the classes of the old spheres
  have hH₂ : ∀ L : BordismB.ClosedOrientedManifold 3,
      Manifold3.IsIntegralHomologySphere (𝓡 3) L.carrier → Subsingleton (H₂ L.carrier) :=
    fun L h => Forms.subsingleton_H₂_of_homologySphere h L.orientation
  have hsplit : ∀ {X : BordismB E3 B3} (z : H₂ (glue X Pt).carrier), ∃ x p,
      z = push₂ (inlMap X Pt) x + push₂ (inrMap X Pt) p := fun {X} z => by
    obtain ⟨⟨x, p⟩, hz⟩ := (bijective_glue X Pt hS3.2.2.2.2.2
      (hH₂ B3 hS3)).2 z
    exact ⟨x, p, hz.symm⟩
  have hqp : ∀ z : H₂ (glue P₁ Pt).carrier, ∃ q p,
      z = push₂ (inlMap P₁ Pt) q + push₂ (inrMap P₁ Pt) p := fun z => by
    obtain ⟨⟨q, p⟩, hz⟩ := (bijective_glue P₁ Pt hS3.2.2.2.2.2
      (hH₂ B3 hS3)).2 z
    exact ⟨q, p, hz.symm⟩
  choose q p hqp using fun l =>
    hqp (push₂ (⟨χ, χ.continuous⟩ : C(_, _)) (coreClass γ (hS.sphereTube l)))
  choose x' p' hx' using fun l => hsplit (coreClass γ (hb'.sphereTube l))
  choose y hy using fun l =>
    (bijective_push₂_compl_closedBall hi.isOpenEmbedding).2 (push₂ (inrMap W P₁) (q l))
  choose y' hy' using fun l =>
    (bijective_push₂_compl_closedBall hi'.isOpenEmbedding).2 (x' l)
  have hl := fun l => hold γ l (y l) (p l) ((hclass γ l (q l) (p l) (hqp l)).trans (by rw [hy l]))
  have hl' := fun l => hold' γ l (y' l) (p' l) ((hx' l).trans (by rw [hy' l]))
  have hlin : ∀ {X : BordismB E3 B3} (x : H₂ X.carrier),
      push₂ (inlMap X Pt) x = push₂ (inlMap X Pt) x + push₂ (inrMap X Pt) 0 := fun x => by
    rw [map_zero, add_zero]
  intro a b
  induction a using Fin.addCases with
  | left a =>
    induction b using Fin.addCases with
    | left b =>
      rw [hl, hl', hQT, hkk, hy a, hy' b, hψq, ← hQT', ← hx' b,
        ← hclass' γ a (q a) (p a) (hqp a), hdual' C Q' hQ' γ hγ]
      simp only [Fin.castAdd_inj]
    | right b =>
      rw [hl, hnew', hlin (coreClass γ (hV'.sphereTube b)), hQT, hk0,
        if_neg (fun e => by simp [Fin.ext_iff] at e; omega)]
      simp
  | right a =>
    induction b using Fin.addCases with
    | left b =>
      rw [hnew, hl', hlin (coreClass γ (hV.sphereTube a)), hQT, h0k,
        if_neg (fun e => by simp [Fin.ext_iff] at e; omega)]
      simp
    | right b =>
      rw [hnew, hnew', hlin (coreClass γ (hV.sphereTube a)),
        hlin (coreClass γ (hV'.sphereTube b)), hQT, hdd a b]
      simp [Fin.natAdd_inj]

end SimplyConnectedFour

end
