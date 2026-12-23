/-
The twist of two commuting actions on the fibre over a point.
-/
import Canon.Lemmas.StatementNotions.GenusOne.FaithfulFibre
import Canon.Lemmas.StatementNotions.GenusOne.RMatrixLegs

/-!
# The twist on the fibre over a point

Let an algebra `F` and a Hopf algebra act on a free module by commuting actions, such that the
composites of `F` with one linear form are all linear forms.  Then the Hopf algebra acts through a
twist in `F`.  A faithful representation of its fibre at the unit and an intertwiner of products
show that the twist is injective on the fibre over a point.

## Main results

* `StatementNotions.GenusOne.mem_ker_smul_top_of_twist`
-/

open Coalgebra HopfAlgebra Module TensorProduct

namespace StatementNotions.GenusOne

section Reduction

variable {k S P : Type*} [Field k] [CommRing S] [Algebra k S] [AddCommGroup P] [Module S P]
  [Module k P] [IsScalarTower k S P]

/-- The endomorphisms of a module act on its fibre. -/
private def fibreEnd (I : Ideal S) :
    End S P →ₐ[k] End S (P ⧸ (I • ⊤ : Submodule S P)) where
  toFun f := Submodule.mapQ _ _ f (Submodule.smul_top_le_comap_smul_top I f)
  map_one' := Submodule.linearMap_qext _ rfl
  map_mul' _ _ := Submodule.linearMap_qext _ rfl
  map_zero' := Submodule.linearMap_qext _ rfl
  map_add' _ _ := Submodule.linearMap_qext _ rfl
  commutes' _ := Submodule.linearMap_qext _ rfl

/-- A linear form takes values in the ideal on the multiples of the ideal. -/
private theorem apply_mem_of_mem_smul_top {M : Type*} [AddCommGroup M] [Module S M] {I : Ideal S}
    (φ : M →ₗ[S] S) {x : M} (hx : x ∈ I • (⊤ : Submodule S M)) : φ x ∈ I := by
  have h := Submodule.smul_top_le_comap_smul_top I φ hx
  rwa [Submodule.mem_comap, smul_eq_mul, Ideal.mul_top] at h

end Reduction

variable {k S P F U : Type*} [Field k] [CommRing S] [Algebra k S] [AddCommGroup P] [Module S P]
  [Module k P] [IsScalarTower k S P] [Ring F] [Algebra S F] [Algebra k F] [Ring U] [HopfAlgebra k U]
  {p : Dual S P} {l : F →ₐ[S] End S P}

/-- **The twist of two commuting actions is injective on the fibre**, if the fibre at the unit has a
faithful representation `V` with an intertwiner `T` between `V ⊗ P` and a multiple of `P`. -/
theorem mem_ker_smul_top_of_twist [Module.Free S P] [Module.Finite S P] [Nontrivial P]
    (hp : Function.Bijective fun f : F => p ∘ₗ l f) {j : U →ₐ[k] F} {r : U →ₐ[k] End S P}
    (hr : ∀ f u, Commute (l f) (r u)) {θ : U →ₐ[k] F}
    (hθ : ∀ u, p ∘ₗ l (θ (antipode k u)) = p ∘ₗ r u)
    (hS : Function.Bijective (antipode k (A := U))) {V : Type*} [AddCommGroup V] [Module k V]
    {ρ : U →ₐ[k] End k V} {L L' : End k V ⊗[k] U} (h : IsRMatrixOn ρ L L')
    {T : End k V ⊗[k] End S P} (hT : IsUnit T)
    (hTr : ∀ u, T * (1 ⊗ₜ r u) = secondLeg (End k V) r (firstLeg ρ u) * T)
    {Z : Subalgebra k U}
    (hΔ : ∀ z ∈ Z, comul (R := k) z ∈
      LinearMap.range (TensorProduct.map Z.val.toLinearMap Z.val.toLinearMap))
    (hSZ : ∀ z ∈ Z, antipode k z ∈ Z)
    (hρ : ∀ u, ρ u = 0 → u ∈ Ideal.span {z | z ∈ Z ∧ counit (R := k) z = 0}) {χ : S →ₐ[k] k}
    (hj : ∀ z ∈ Z, ∃ s t : S, r z = algebraMap S _ s ∧ j (antipode k z) = algebraMap S F t ∧
      χ s = χ t)
    {u : U} (hu : θ u ∈ RingHom.ker χ • (⊤ : Submodule S F)) :
    j u ∈ RingHom.ker χ • (⊤ : Submodule S F) := by
  obtain ⟨v, rfl⟩ := hS.surjective u
  -- the action `r v` vanishes on the fibre
  have h1 (x : P) : p (r v x) ∈ RingHom.ker χ := by
    rw [← LinearMap.comp_apply, ← hθ]
    exact apply_mem_of_mem_smul_top (p ∘ₗ LinearMap.applyₗ x ∘ₗ l.toLinearMap) hu
  have h2 (φ : Dual S P) (x : P) : φ (r v x) ∈ RingHom.ker χ := by
    obtain ⟨f, rfl⟩ := hp.surjective φ
    have h3 := LinearMap.congr_fun (hr f v).eq x
    rw [LinearMap.comp_apply, show l f (r v x) = r v (l f x) from h3]
    exact h1 _
  let b := Module.Free.chooseBasis S P
  have h3 (x : P) : r v x ∈ RingHom.ker χ • (⊤ : Submodule S P) := by
    rw [← b.sum_repr (r v x)]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem_smul (h2 (b.coord i) x) Submodule.mem_top
  let q : End S P →ₐ[k] End S (P ⧸ (RingHom.ker χ • ⊤ : Submodule S P)) :=
    fibreEnd (RingHom.ker χ)
  have hq : q (r v) = 0 :=
    Submodule.linearMap_qext _ (LinearMap.ext fun x => (Submodule.Quotient.mk_eq_zero _).2 (h3 x))
  have hne : Nontrivial (End S (P ⧸ (RingHom.ker χ • ⊤ : Submodule S P))) := by
    obtain ⟨i⟩ := b.index_nonempty
    have : Nontrivial (P ⧸ (RingHom.ker χ • ⊤ : Submodule S P)) := by
      refine Submodule.Quotient.nontrivial_iff.2 fun htop => ?_
      have h4 := apply_mem_of_mem_smul_top (b.coord i) (htop ▸ Submodule.mem_top : b i ∈ _)
      rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same, RingHom.mem_ker,
        map_one] at h4
      exact one_ne_zero h4
    infer_instance
  -- the centre acts on the fibre by a character
  have hinj := (algebraMap k (End S (P ⧸ (RingHom.ker χ • ⊤ : Submodule S P)))).injective
  have hs (s : S) : q (algebraMap S _ s) = algebraMap k _ (χ s) := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun x => (Submodule.Quotient.eq _).2 ?_)
    have h4 : s - algebraMap k S (χ s) ∈ RingHom.ker χ := by
      rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]
    have h5 := Submodule.smul_mem_smul h4 (Submodule.mem_top : x ∈ (⊤ : Submodule S P))
    rwa [sub_smul, algebraMap_smul] at h5
  choose s t hrs hjt hst using hj
  let x : Z →ₐ[k] k :=
    { toFun := fun z => χ (s z z.2)
      map_one' := hinj (by
        rw [← hs, ← hrs]
        exact (map_one (q.comp r)).trans (map_one _).symm)
      map_mul' := fun z w => hinj (by
        rw [map_mul, ← hs, ← hs, ← hs, ← hrs, ← hrs, ← hrs, ← map_mul, ← map_mul]
        rfl)
      map_zero' := hinj (by
        rw [← hs, ← hrs]
        exact (map_zero (q.comp r)).trans (map_zero _).symm)
      map_add' := fun z w => hinj (by
        rw [map_add, ← hs, ← hs, ← hs, ← hrs, ← hrs, ← hrs, ← map_add, ← map_add]
        rfl)
      commutes' := fun c => hinj (by
        rw [← hs, ← hrs]
        exact ((q.comp r).commutes c)) }
  have hx (z : Z) : (q.comp r) z = algebraMap k _ (x z) := by
    rw [AlgHom.comp_apply, hrs _ z.2, hs]
    rfl
  -- the intertwiner for the opposite coproduct
  obtain ⟨T₁, hT₁, hT₁'⟩ := isUnit_iff_exists.1 hT
  obtain ⟨R₁, hR₁, hR₁'⟩ := isUnit_iff_exists.1 (h.isUnit_lower.map (secondLeg (End k V) r))
  have hTR (u : U) : (1 ⊗ₜ r u) * (T₁ * R₁) =
      T₁ * R₁ * secondLeg (End k V) r (firstLegOp ρ u) := by
    have h4 : (1 ⊗ₜ r u) * T₁ = T₁ * secondLeg (End k V) r (firstLeg ρ u) := by
      calc (1 ⊗ₜ r u) * T₁ = T₁ * (T * (1 ⊗ₜ r u)) * T₁ := by rw [← mul_assoc T₁, hT₁', one_mul]
        _ = _ := by rw [hTr, mul_assoc, mul_assoc, hT₁, mul_one]
    have h5 : secondLeg (End k V) r (firstLeg ρ u) * R₁ =
        R₁ * secondLeg (End k V) r (firstLegOp ρ u) := by
      calc _ = R₁ * (secondLeg (End k V) r L * secondLeg (End k V) r (firstLeg ρ u)) * R₁ := by
            rw [← mul_assoc R₁, hR₁', one_mul]
        _ = _ := by rw [← map_mul, h.lower_mul, map_mul, mul_assoc, mul_assoc, hR₁, mul_one]
    rw [← mul_assoc, h4, mul_assoc, h5, mul_assoc]
  have hv := mem_span_of_apply_eq_zero hΔ hSZ hρ hx
    (T := secondLeg (End k V) q (T₁ * R₁))
    (((isUnit_iff_exists.2 ⟨T, hT₁', hT₁⟩).mul (isUnit_iff_exists.2 ⟨_, hR₁', hR₁⟩)).map _)
    (fun u => by
      have h4 := congrArg (secondLeg (End k V) q) (hTR u)
      rw [map_mul, map_mul _ (T₁ * R₁)] at h4
      refine h4.trans (congrArg _ ?_)
      have h5 : (secondLeg (End k V) q).comp ((secondLeg (End k V) r).comp
          (Algebra.TensorProduct.map ρ (.id k U))) = Algebra.TensorProduct.map ρ (q.comp r) :=
        Algebra.TensorProduct.ext' fun a b => rfl
      exact DFunLike.congr_fun h5 (TensorProduct.comm k U U (comul u))) hq
  have key : ∀ a ∈ Ideal.span {z | ∃ w : Z, x w = 0 ∧ (w : U) = z},
      j (antipode k a) ∈ RingHom.ker χ • (⊤ : Submodule S F) := fun a ha => by
    induction ha using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨w, hw, rfl⟩ := hz
      rw [hjt _ w.2, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem_smul ((hst _ w.2).symm.trans hw) Submodule.mem_top
    | zero => simp
    | add a b _ _ ha hb =>
      rw [map_add, map_add]
      exact add_mem ha hb
    | smul a c _ hc =>
      rw [smul_eq_mul, antipode_mul_antidistrib, map_mul]
      exact Submodule.smul_top_le_comap_smul_top _ (LinearMap.mulRight S (j (antipode k a))) hc
  exact key v hv

end StatementNotions.GenusOne
