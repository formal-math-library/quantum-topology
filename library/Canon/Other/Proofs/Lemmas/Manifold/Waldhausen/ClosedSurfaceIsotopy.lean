import Canon.Other.Proofs.Lemmas.Knot.TorusClass
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.Main
import Canon.Other.Proofs.Lemmas.Manifold.Surface.IsotopicDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Basic
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Classification

/-!
# Inner homeomorphisms of closed surfaces

A homeomorphism of a closed connected oriented surface with non-trivial fundamental group that acts
on the group as an inner automorphism is isotopic to the identity.

Route: the homeomorphism is isotopic to a diffeomorphism, to which Baer's theorem on the standard
surface applies along the classification.

## Main results

* `Canon.isIsotopicToIdRel_of_inner`
-/

noncomputable section

open Set
open scoped Manifold ContDiff unitInterval

namespace Canon

/-- **Baer's theorem for homeomorphisms**: a homeomorphism of a closed surface with non-trivial
fundamental group that acts on it as an inner automorphism is isotopic to the identity. -/
theorem isIsotopicToIdRel_of_inner {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ConnectedSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (o : ManifoldOrientation (𝓡 2) S) {x : S} (hπ : Nontrivial (FundamentalGroup S x))
    {f : S ≃ₜ S} (q : Path (f x) x)
    (h : ∀ a, FundamentalGroup.fundamentalGroupMulEquivOfPath q
      (FundamentalGroup.map (f : C(S, S)) x a) = a) :
    IsIsotopicToIdRel ∅ f := by
  obtain ⟨g, ⟨e⟩⟩ : ∃ g, Nonempty (S ≃ₘ⟮𝓡 2, 𝓡 2⟯ HandlebodyProfile.Surface g) :=
    let ⟨g, e, _⟩ := StandardSurface.exists_diffeomorph_standardSurface
      ({ carrier := S, orientation := o } : ClosedOrientedManifold 2)
    ⟨g, ⟨e⟩⟩
  have hg : 1 ≤ g := by
    by_contra hg
    obtain rfl : g = 0 := by omega
    obtain ⟨d⟩ := QuantumRep.nonempty_mulEquiv_surfaceGroup
      (S := ({ carrier := S, orientation := o } : ClosedOrientedManifold 2)) (g := 0)
      ((StandardSurface.isSurfaceOfType 0).of_homeomorph e.toHomeomorph.symm) x
    have := CharacterVariety.subsingleton_orientableWord_zero
    exact not_subsingleton _ d.toEquiv.subsingleton
  obtain ⟨Φ, H, hH, hH0, hH1⟩ := exists_diffeomorph_areIsotopic f
  -- the diffeomorphism is inner as well
  obtain ⟨p, hp⟩ := exists_mulEquiv_of_homotopic
    (F := (f : C(S, S))) (G := (Φ.toHomeomorph : C(S, S)))
    ⟨{ toFun := fun z => (H z).2
       continuous_toFun := continuous_snd.comp H.continuous
       map_zero_left := fun z => congrArg Prod.snd (hH0 z)
       map_one_left := fun z => congrArg Prod.snd (hH1 z) }⟩ (x := x) rfl rfl
  let q' : Path (Φ x) x := p.symm.trans q
  have hq' : ∀ a : Path x x, (q'.symm.trans ((a.map Φ.continuous).trans q')).Homotopic a := by
    intro a
    have h1 := hp (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a))
    have h2 := h (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a))
    simp only [FundamentalGroup.mapOfEq_apply] at h1
    rw [Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.cast_rfl_rfl] at h1
    let P : Path.Homotopic.Quotient (f x) (Φ x) := Path.Homotopic.Quotient.mk p
    let w : Path.Homotopic.Quotient (f x) x := Path.Homotopic.Quotient.mk q
    let z : Path.Homotopic.Quotient (f x) (f x) := Path.Homotopic.Quotient.mk (a.map f.continuous)
    have h1' : P.symm.trans (z.trans P) = Path.Homotopic.Quotient.mk (a.map Φ.continuous) := h1
    have h2' : w.symm.trans (z.trans w) = Path.Homotopic.Quotient.mk a := h2
    apply Path.Homotopic.Quotient.exact
    show (P.symm.trans w).symm.trans
      ((Path.Homotopic.Quotient.mk (a.map Φ.continuous)).trans (P.symm.trans w)) = _
    rw [← h1', ← h2']
    have hPw : ∀ {u v r : S} (A : Path.Homotopic.Quotient u v) (B : Path.Homotopic.Quotient u r),
        (A.symm.trans B).symm = B.symm.trans A := fun A B => by
      induction A using Path.Homotopic.Quotient.ind with | mk a => ?_
      induction B using Path.Homotopic.Quotient.ind with | mk b => ?_
      exact congrArg Path.Homotopic.Quotient.mk ((Path.trans_symm _ _).trans
        (by rw [Path.symm_symm]))
    rw [hPw]
    simp [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc P P.symm]
  -- carried to the standard surface
  let k : HandlebodyProfile.Surface g ≃ₜ HandlebodyProfile.Surface g :=
    (e.symm.toHomeomorph.trans Φ.toHomeomorph).trans e.toHomeomorph
  have hk : k ∈ diffeomorphismGroup (𝓡 2) (HandlebodyProfile.Surface g) :=
    ⟨e.contMDiff.comp (Φ.contMDiff.comp e.symm.contMDiff),
      e.contMDiff.comp (Φ.symm.contMDiff.comp e.symm.contMDiff)⟩
  let Q : Path (k (e x)) (e x) := (q'.map e.continuous).cast
    (congrArg (fun z => e (Φ z)) (e.symm_apply_apply x)) rfl
  have hQ : ∀ a, FundamentalGroup.fundamentalGroupMulEquivOfPath Q
      (FundamentalGroup.map (k : C(HandlebodyProfile.Surface g, HandlebodyProfile.Surface g))
        (e x) a) = a := by
    intro a
    induction a using Path.Homotopic.Quotient.ind with | mk γ => ?_
    let a' : Path x x := (γ.map e.symm.continuous).cast (e.symm_apply_apply x).symm
      (e.symm_apply_apply x).symm
    show Path.Homotopic.Quotient.mk (Q.symm.trans ((γ.map k.continuous).trans Q)) =
      Path.Homotopic.Quotient.mk γ
    have h1 : γ = a'.map e.continuous := Path.ext (funext fun t => by simp [a'])
    have h2 : Q.symm.trans ((γ.map k.continuous).trans Q) =
        (q'.symm.trans ((a'.map Φ.continuous).trans q')).map e.continuous :=
      Path.ext (funext fun t => by
        simp only [Path.trans_apply, Path.map_coe, Function.comp_apply, Path.symm_apply,
          Path.cast_coe, Q, a', k]
        split_ifs <;> rfl)
    rw [h2, h1]
    exact Path.Homotopic.Quotient.eq.2 ((hq' a').map ⟨e, e.continuous⟩)
  obtain ⟨F, G, hF, hG, hGF, hFG, -, hF0, hF1⟩ :=
    Baer.isSmoothlyIsotopicToId_of_inner hg k hk Q hQ
  have hFc := hF.continuous
  have hGc := hG.continuous
  have he := e.continuous
  have he' := e.symm.continuous
  have hΦ : IsIsotopicToIdRel ∅ Φ.toHomeomorph := by
    refine ⟨{ toFun := fun z => (z.1, e.symm (F ((z.1 : ℝ), e z.2)))
              invFun := fun z => (z.1, e.symm (G ((z.1 : ℝ), e z.2)))
              left_inv := fun z => by simp [hGF]
              right_inv := fun z => by simp [hFG]
              continuous_toFun := by fun_prop
              continuous_invFun := by fun_prop }, fun _ => rfl, fun y => ?_, fun y => ?_,
      fun _ _ hz => absurd hz (notMem_empty _)⟩
    · simp [hF0]
    · simp [hF1, k]
  have hdiff : IsIsotopicToIdRel ∅ (f.symm.trans Φ.toHomeomorph) :=
    ⟨((Homeomorph.refl I).prodCongr f.symm).trans H, fun z => hH _,
      fun y => (hH0 (f.symm y)).trans (by simp), fun y => hH1 (f.symm y),
      fun _ _ hz => absurd hz (notMem_empty _)⟩
  rw [show f = Φ.toHomeomorph.trans (f.symm.trans Φ.toHomeomorph).symm from
    Homeomorph.ext fun y => by simp]
  exact hΦ.trans hdiff.symm

end Canon

end
