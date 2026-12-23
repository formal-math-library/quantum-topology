/-
Gluings of holomorphic symplectic varieties with scalings.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Power
import Canon.Lemmas.Hamiltonian.Powers
import Canon.Lemmas.Supplements.Hamiltonian.ClosedVariety
import Canon.Lemmas.Supplements.Hamiltonian.SymplecticComposite
import Canon.Lemmas.Supplements.MooreTachikawa.ScaledTheory
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.CotangentProduct
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.ReducedComposite
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.SlTwo.Capping

/-!
# Gluings of symplectic varieties

Examples of gluings in which the action of `ℂ^×` is seen.

## Main definitions

* `Supplements.inertVariety`: a symplectic variety on which copies of a group act trivially.
* `Supplements.inertPoint`: the point.

## Main results

* `Supplements.isGluingAlong_trinionVariety_capVariety`: the capped trinion of `SL₂`.
* `Supplements.isGluingAlong_inertPoint`: gluing with a point keeps the scaling.
* `Supplements.not_isGluingAlong_inertPoint`: it gives no other scaling.
-/

noncomputable section

section Composite

open TensorProduct HopfAlgebra HamiltonianAlgebra FurtherNotions.Hamiltonian
open FurtherTheorems.MooreTachikawa FurtherTheorems.MooreTachikawa.Correspondence

variable {G H K : ComplexAlgebraicGroup} {X : Correspondence G H} {Y : Correspondence H K}
  {Z : Correspondence G K} {π : invariants X Y →ₐ[ℂ] Z.carrier}

namespace Supplements.Hamiltonian

/-- The functions that vanish on the zero locus of the moment map. -/
private theorem radical_momentIdeal_correspondence (X : Correspondence G H)
    (Y : Correspondence H K) :
    (momentIdeal X.toAlgebra Y.toAlgebra).radical = zeroLocusIdeal X Y :=
  congrArg (fun s ↦ (Ideal.span s).radical) (Set.ext fun _ ↦
    ⟨fun ⟨p, hp⟩ ↦ ⟨p.2, hp⟩, fun ⟨η, hη⟩ ↦ ⟨⟨(), η⟩, hη⟩⟩)

/-- The composite of two correspondences is the quotient of the functions on the product that the
middle group fixes by those that vanish on the zero locus, with the scaling of the product. -/
private theorem isReduction_iff_outer : IsReduction X Y Z π ↔
    IsSubquotient (outer X.toAlgebra Y.toAlgebra) Z.toAlgebra
      (momentIdeal X.toAlgebra Y.toAlgebra).radical (invariants X Y) π ∧
    ∀ t z, ∃ r : invariants X Y, r.1 = Algebra.TensorProduct.map (X.scaling.act t)
      (Y.scaling.act t) z.1 ∧ π r = Z.scaling.act t (π z) := by
  rw [radical_momentIdeal_correspondence, isSubquotient_outer_iff]
  exact ⟨fun h ↦ ⟨⟨fun x ↦ (h.surjective x).imp fun z hz ↦ ⟨z.2, hz⟩, h.eq_zero_iff,
    fun z w _ _ ↦ h.bracket z w, fun _ ↦ h.source_act, fun _ ↦ h.target_act,
      fun _ ↦ h.source_comoment, fun _ ↦ h.target_comoment⟩, h.scaling_act⟩,
    fun ⟨⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, h₈⟩ ↦ ⟨fun x ↦ (h₁ x).imp fun _ ↦ And.right, h₂,
      fun z w ↦ h₃ z w z.2 w.2, h₄ (), h₅ (), h₆ (), h₇ (), h₈⟩⟩

/-- Over a reductive group the composites of two correspondences are the composites of their
Hamiltonian varieties. -/
private theorem isSymplecticComposite_varieties_iff (hH : IsReductive ℂ H.functions) :
    X.toVariety.IsSymplecticComposite Y.toVariety Z.toVariety ↔ X.IsComposite Y Z := by
  have : Algebra.Smooth ℂ H.functions := hH.1
  have : Nontrivial H.functions :=
    (Bialgebra.counitAlgHom ℂ H.functions).toRingHom.domain_nontrivial
  obtain ⟨μ, hμ⟩ := RightComodule.exists_isNormalizedIntegral hH.hasStableComplements
  refine (isSymplecticComposite_iff_fixed (μ := fun _ ↦ μ) (fun _ ↦ hμ) (S := invariants X Y)
    fun z ↦ Algebra.mem_iInf.trans ⟨fun hz _ ↦ hz, fun hz ↦ hz ()⟩).trans
      (exists_congr fun π ↦ Iff.trans ?_ isReduction_iff_outer.symm)
  exact and_congr_right fun _ ↦ ⟨fun h ↦ h trivial, fun h _ ↦ h⟩

end Supplements.Hamiltonian

end Composite

open TensorProduct HopfAlgebra ComplexAlgebraicGroup HamiltonianAlgebra HamiltonianWitness
open FurtherTheorems.MooreTachikawa Supplements.MooreTachikawa

namespace Supplements

section Product

variable {G H : ComplexAlgebraicGroup} {A : Type} [CommRing A] [Algebra ℂ A]
  {P : PoissonAlgebra ℂ A} {a : HamiltonianAction P G} {b : HamiltonianAction P H}

/-- The first factor of a product of groups acts as it does by itself. -/
theorem prodAction_act_left (hab : CommutingActions a b) (g : G.Point) :
    (prodAction a b hab).act (pointMk g unitPoint) = a.act g :=
  AlgHom.ext fun x ↦ by
    rw [prodAction_act, pointFst_pointMk, pointSnd_pointMk, b.act_unitPoint]

/-- The second factor of a product of groups acts as it does by itself. -/
theorem prodAction_act_right (hab : CommutingActions a b) (h : H.Point) :
    (prodAction a b hab).act (pointMk unitPoint h) = b.act h :=
  AlgHom.ext fun x ↦ by
    rw [prodAction_act, pointFst_pointMk, pointSnd_pointMk, a.act_unitPoint]

/-- The moment map of the first factor. -/
theorem prodAction_comoment_left (hab : CommutingActions a b) (ξ : G.LieAlg) :
    (prodAction a b hab).comoment (PointDerivation.map (inFst G H) ξ) = a.comoment ξ := by
  rw [prodAction_comoment, map_fst_map_inFst, map_snd_map_inFst, map_zero, add_zero]

/-- The moment map of the second factor. -/
theorem prodAction_comoment_right (hab : CommutingActions a b) (η : H.LieAlg) :
    (prodAction a b hab).comoment (PointDerivation.map (inSnd G H) η) = b.comoment η := by
  rw [prodAction_comoment, map_fst_map_inSnd, map_snd_map_inSnd, map_zero, zero_add]

end Product

/-- **The trinion of `SL₂` capped at the third leg is the cotangent bundle** of `SL₂`, with the
scaling of its fibres: the first leg translates on the left and the second on the right. -/
theorem isGluingAlong_trinionVariety_capVariety
    {C : Correspondence (specialLinear 2) (specialLinear 2)} (hC : C.IsCotangent)
    {e : {a : Fin 3 // a ≠ 2} ⊕ {b : Unit // b ≠ ()} ≃ Unit ⊕ Unit}
    (he₀ : e (.inl ⟨0, by decide⟩) = .inl ()) (he₁ : e (.inl ⟨1, by decide⟩) = .inr ()) :
    trinionVariety.IsGluingAlong capVariety (unsplit C.toVariety) 2 () e := by
  obtain ⟨π, h₁, h₂, h₃, h₄, -, h₆, -, h₈⟩ :=
    (Hamiltonian.isSymplecticComposite_varieties_iff (isReductive_specialLinear 2)).2
      (isComposite_slTwoCap_slTwoTrinion hC).reverse
  have e₀ : ∀ h, (unsplit C.toVariety).action (e (.inl ⟨0, h⟩)) = C.source := fun _ ↦
    congrArg (unsplit C.toVariety).action he₀
  have e₁ : ∀ h, (unsplit C.toVariety).action (e (.inl ⟨1, h⟩)) = C.target := fun _ ↦
    congrArg (unsplit C.toVariety).action he₁
  have hP := SlTwoTrinion.commutingActions
  have hC := C.commutingActions
  let F (f : slTwoTrinion.carrier →ₐ[ℂ] slTwoTrinion.carrier) :=
    Algebra.TensorProduct.map f (AlgHom.id ℂ slTwoCap.carrier)
  refine isGluingAlong_symplectic_iff.2 ⟨π, h₁, h₂, h₃, ?_, fun i ↦ (i.2 rfl).elim, ?_,
    fun i ↦ (i.2 rfl).elim, h₈⟩
  · rintro ⟨b, hb⟩ g z
    fin_cases b
    · exact (h₄ () (pointMk g unitPoint) z).imp fun r hr ↦
        ⟨hr.1.trans (congrArg (F · z.1) (prodAction_act_left hP g)), hr.2.trans (congrArg (· (π z))
          ((prodAction_act_left hC g).trans (congrArg (·.act g) (e₀ hb).symm)))⟩
    · exact (h₄ () (pointMk unitPoint g) z).imp fun r hr ↦
        ⟨hr.1.trans (congrArg (F · z.1) (prodAction_act_right hP g)), hr.2.trans (congrArg (· (π z))
          ((prodAction_act_right hC g).trans (congrArg (·.act g) (e₁ hb).symm)))⟩
    · exact (hb rfl).elim
  · rintro ⟨b, hb⟩ ξ
    fin_cases b
    · exact (h₆ () (PointDerivation.map (inFst _ _) ξ)).imp fun r hr ↦
        ⟨hr.1.trans (congrArg (· ⊗ₜ[ℂ] 1) (prodAction_comoment_left hP ξ)), hr.2.trans
          ((prodAction_comoment_left hC ξ).trans (congrArg (·.comoment ξ) (e₀ hb).symm))⟩
    · exact (h₆ () (PointDerivation.map (inSnd _ _) ξ)).imp fun r hr ↦
        ⟨hr.1.trans (congrArg (· ⊗ₜ[ℂ] 1) (prodAction_comoment_right hP ξ)), hr.2.trans
          ((prodAction_comoment_right hC ξ).trans (congrArg (·.comoment ξ) (e₁ hb).symm))⟩
    · exact (hb rfl).elim

variable {G : ComplexAlgebraicGroup} {α β γ : Type} {A : Type} [CommRing A] [Algebra ℂ A]
  {P : PoissonAlgebra ℂ A}

/-- A symplectic variety with a scaling on which copies of a group act trivially. -/
def inertVariety (G : ComplexAlgebraicGroup) (α : Type) (hP : P.IsHolomorphicSymplecticVariety)
    (s : Scaling P) : HamiltonianAlgebra (fun _ : α ↦ G) True :=
  { inert G α P with
    isSymplectic := fun _ ↦ hP
    scaling := fun _ ↦ s
    scale_act := fun _ _ t g x ↦ (congrArg (s.act t) (act_trivialAction P G g x)).trans
      (act_trivialAction P G g (s.act t x)).symm
    scale_comoment := fun _ _ _ _ ↦ (map_zero _).trans (smul_zero _).symm }

/-- The point on which copies of a group act trivially. -/
def inertPoint (G : ComplexAlgebraicGroup) (α : Type) : HamiltonianAlgebra (fun _ : α ↦ G) True :=
  inertVariety (P := PoissonPlane.zeroBracket ℂ ℂ) G α
    ⟨inferInstance, inferInstance, fun m hm _ a ha _ ↦ by
      have h : a = 0 := by simpa [(Ideal.eq_bot_or_top m).resolve_right hm.ne_top] using ha
      simp [h]⟩ (trivialScaling ℂ)

/-- Gluing with a point along a group that acts trivially changes nothing, not even the scaling. -/
theorem isGluingAlong_inertPoint (hP : P.IsHolomorphicSymplecticVariety) (s : Scaling P)
    (i : α) (j : β) (e : {a // a ≠ i} ⊕ {b // b ≠ j} ≃ γ) :
    (inertVariety G α hP s).IsGluingAlong (inertPoint G β) (inertVariety G γ hP s)
      i j e := by
  let X := ((inertVariety G α hP s).reindex (factorLast i)).split
  let Y := ((inertPoint G β).reindex ((Equiv.sumComm _ _).trans (factorLast j))).split
  let r : A ⊗[ℂ] ℂ ≃ₐ[ℂ] A := Algebra.TensorProduct.rid ℂ ℂ A
  have := hP.isReduced
  have hI : ∀ z : A ⊗[ℂ] ℂ, z ∈ (momentIdeal X.underlying Y.underlying).radical → z = 0 := by
    rintro z ⟨n, hn⟩
    have h : z ^ n = 0 := by
      refine Ideal.mem_bot.1 ((Ideal.span_le.2 ?_) hn)
      rintro _ ⟨⟨b, ξ⟩, rfl⟩
      refine Ideal.mem_bot.2 ?_
      change (0 : A) ⊗ₜ[ℂ] (1 : ℂ) + (1 : A) ⊗ₜ[ℂ] (0 : ℂ) = 0
      rw [zero_tmul, tmul_zero, add_zero]
    exact r.injective ((IsReduced.eq_zero _ ⟨n, by rw [← map_pow, h, map_zero]⟩ : r z = 0).trans
      (map_zero r).symm)
  have hid : ∀ g : G.Point, (trivialAction P G).act g = AlgHom.id ℂ A := fun g ↦
    AlgHom.ext (act_trivialAction P G g)
  have hid' : ∀ g : G.Point, (trivialAction (PoissonPlane.zeroBracket ℂ ℂ) G).act g =
      AlgHom.id ℂ ℂ := fun g ↦ AlgHom.ext (act_trivialAction _ G g)
  have hfix : ∀ (J : Ideal (A ⊗[ℂ] ℂ)) (z : A ⊗[ℂ] ℂ),
      z ∈ invariantsModulo X.underlying Y.underlying J := fun J z b g ↦ by
    have hd : Algebra.TensorProduct.map ((trivialAction P G).act g)
        ((trivialAction (PoissonPlane.zeroBracket ℂ ℂ) G).act g) z = z := by
      rw [hid, hid', Algebra.TensorProduct.map_id, AlgHom.id_apply]
    have h0 : diagonalAct X.underlying Y.underlying b g z = z := hd
    exact (sub_eq_zero.2 h0).symm ▸ J.zero_mem
  have hl : ∀ (g : G.Point) (z : A ⊗[ℂ] ℂ), r (Algebra.TensorProduct.map
      ((trivialAction P G).act g) (AlgHom.id ℂ ℂ) z) = (trivialAction P G).act g (r z) :=
    fun g z ↦ by rw [hid, Algebra.TensorProduct.map_id, AlgHom.id_apply, AlgHom.id_apply]
  have hr : ∀ (g : G.Point) (z : A ⊗[ℂ] ℂ), r (Algebra.TensorProduct.map (AlgHom.id ℂ A)
      ((trivialAction (PoissonPlane.zeroBracket ℂ ℂ) G).act g) z) =
        (trivialAction P G).act g (r z) :=
    fun g z ↦ by rw [hid, hid', Algebra.TensorProduct.map_id, AlgHom.id_apply, AlgHom.id_apply]
  have hs : ∀ t (z : A ⊗[ℂ] ℂ), r (Algebra.TensorProduct.map (s.act t)
      ((trivialScaling ℂ).act t) z) = s.act t (r z) := fun t z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul a c => simp [r, trivialScaling_act]
  exact isGluingAlong_symplectic_iff.2 ⟨r.toAlgHom.comp (Subalgebra.val _),
    fun x ↦ ⟨⟨r.symm x, hfix _ _⟩, r.apply_symm_apply x⟩,
    fun z ↦ ⟨fun h ↦ (r.injective (h.trans (map_zero r).symm) : z.1 = 0) ▸ Ideal.zero_mem _,
      fun h ↦ (congrArg r (hI z.1 h)).trans (map_zero r)⟩,
    ⟨fun z ↦ ⟨z, hfix _ _, rfl⟩, fun z w _ _ ↦ ⟨⟨_, hfix _ _⟩, rfl, rid_bracket P z.1 w.1⟩⟩,
    fun _ g z ↦ ⟨⟨_, hfix _ _⟩, rfl, hl g z.1⟩, fun _ g z ↦ ⟨⟨_, hfix _ _⟩, rfl, hr g z.1⟩,
    fun _ _ ↦ ⟨⟨_, hfix _ _⟩, rfl, (congrArg r (zero_tmul A (1 : ℂ))).trans (map_zero r)⟩,
    fun _ _ ↦ ⟨⟨_, hfix _ _⟩, rfl, (congrArg r (tmul_zero ℂ (1 : A))).trans (map_zero r)⟩,
    fun _ t z ↦ ⟨⟨_, hfix _ _⟩, rfl, hs t z.1⟩⟩

open GarsideBaxter.MooreTachikawa in
/-- Planes with the weights `(1, 1)` and `(2, 0)` are told apart by gluing. -/
theorem not_isGluingAlong_inertPoint (i : α) (j : β) (e : {a // a ≠ i} ⊕ {b // b ≠ j} ≃ γ) :
    ¬ (inertVariety G α isHolomorphicSymplecticVariety_plane
        (planeScaling 1 1 rfl)).IsGluingAlong (inertPoint G β)
      (inertVariety G γ isHolomorphicSymplecticVariety_plane
        (planeScaling 2 0 rfl)) i j e := fun h ↦ by
  obtain ⟨f, -, -, -, hf⟩ := IsSymplecticComposite.isomorphic
    ⟨AlgEquiv.refl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
    ⟨AlgEquiv.refl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
    (isGluingAlong_symplectic_iff.1 (isGluingAlong_inertPoint isHolomorphicSymplecticVariety_plane
      (planeScaling 1 1 rfl) i j e)) (isGluingAlong_symplectic_iff.1 h)
  exact not_exists_conj_planeScaling ⟨f, hf trivial⟩

end Supplements

end
