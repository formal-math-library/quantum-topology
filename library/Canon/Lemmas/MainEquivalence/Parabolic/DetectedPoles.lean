import Canon.Lemmas.LanglandsTheory.Tori.ModelSections.DiscProduct
import Canon.Lemmas.MainEquivalence.Parabolic.BoundedPositions
import Canon.Lemmas.MainEquivalence.Parabolic.GraphIdeals
import Canon.Lemmas.MainEquivalence.Parabolic.PoleOrder
import Canon.Lemmas.MainEquivalence.Parabolic.RegularFunctions

/-!
# Poles of modifications after changes of parameters

Inverse images of modifications have no larger poles, and the same ones if the map of parameters is
injective.

## Main results

* `MainEquivalence.HasPolesLE.of_isPush`: poles of inverse images.
* `MainEquivalence.HasPolesLE.of_injective`: poles are seen after injective changes.
* `MainEquivalence.ContainsLattice.of_injective`: lattices are seen after injective changes.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.SchemeTorsor HopfAlgebra
  ClassicalLanglands LanglandsStatement BeilinsonDrinfeldGrassmannian

namespace MainEquivalence

/-- Multiples of submodules after a change of scalars. -/
theorem map_smul_span_image_le {S S' M M' : Type*} [CommRing S] [CommRing S'] [AddCommGroup M]
    [Module S M] [AddCommGroup M'] [Module S' M'] {σ : S →+* S'} (f : M →ₛₗ[σ] M') {I J : Ideal S}
    {N N' : Submodule S M} (h : I • N ≤ J • N') :
    I.map σ • Submodule.span S' (f '' N) ≤ J.map σ • Submodule.span S' (f '' N') := by
  rw [Ideal.map, Submodule.span_smul_span, Submodule.span_le]
  rintro _ hx
  obtain ⟨_, ⟨s, hs, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩ := hx
  have h₁ := h (Submodule.smul_mem_smul hs hw)
  change σ s • f w ∈ _
  rw [← f.map_smulₛₗ]
  refine Submodule.smul_induction_on (p := fun v ↦ f v ∈ _) h₁ (fun t ht v hv ↦ ?_)
    fun v v' hv hv' ↦ ?_
  · rw [f.map_smulₛₗ]
    exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem σ ht)
      (Submodule.subset_span ⟨v, hv, rfl⟩)
  · rw [map_add]
    exact add_mem hv hv'

/-- Functions with poles bounded by an ideal take its multiples of a submodule into the submodule.
-/
theorem smul_mem_of_mem_smul {S K M : Type*} [CommRing S] [CommRing K] [Algebra S K]
    [AddCommGroup M] [Module S M] [Module K M] [IsScalarTower S K M] {I : Ideal S} {b : K}
    (hb : ∀ s ∈ I, algebraMap S K s * b ∈ (algebraMap S K).range) {N : Submodule S M} {x : M}
    (hx : x ∈ I • N) : b • x ∈ N := by
  refine Submodule.smul_induction_on (p := fun x ↦ b • x ∈ N) hx (fun s hs x hx ↦ ?_)
    fun x y hx hy ↦ ?_
  · obtain ⟨c, hc⟩ := hb s hs
    rw [← algebraMap_smul K s, smul_smul, mul_comm, ← hc, algebraMap_smul]
    exact N.smul_mem c hx
  · rw [smul_add]
    exact add_mem hx hy

/-- A vector lies in `I N` when its multiples by the inverse of the ideal `I` lie in `N`. -/
theorem mem_smul_of_forall_smul_mem {S K M ι : Type*} [CommRing S] [CommRing K] [Algebra S K]
    [AddCommGroup M] [Module S M] [Module K M] [IsScalarTower S K M] {I J : Ideal S} [Fintype ι]
    {t : ι → S} {q : ι → K} (ht : ∀ j, t j ∈ I * J)
    (hq : ∀ j, ∀ s ∈ I * J, algebraMap S K s * q j ∈ (algebraMap S K).range)
    (h₁ : ∑ j, algebraMap S K (t j) * q j = 1) {N : Submodule S M} {x : M}
    (hx : ∀ b : K, (∀ s ∈ I, algebraMap S K s * b ∈ (algebraMap S K).range) → b • x ∈ N) :
    x ∈ I • N := by
  rw [← one_smul K x, ← h₁, Finset.sum_smul]
  refine sum_mem fun j _ ↦ ?_
  refine Submodule.mul_induction_on (C := fun t ↦ (algebraMap S K t * q j) • x ∈ I • N) (ht j)
    (fun s hs t ht ↦ ?_) fun s t hs ht ↦ ?_
  · rw [map_mul, mul_assoc, mul_smul, algebraMap_smul]
    refine Submodule.smul_mem_smul hs (hx _ fun s hs ↦ ?_)
    rw [← mul_assoc, ← map_mul]
    exact hq j _ (Ideal.mul_mem_mul hs ht)
  · rw [map_add, add_mul, add_smul]
    exact add_mem hs ht

/-- Functions with poles bounded by an ideal after a change of rings. -/
theorem algebraMap_mul_mem_range_of_mem_map {S K S' K' : Type*} [CommRing S] [CommRing K]
    [Algebra S K] [CommRing S'] [CommRing K'] [Algebra S' K'] {σ : S →+* S'} {β : K →+* K'}
    (h : ∀ s, β (algebraMap S K s) = algebraMap S' K' (σ s)) {I : Ideal S} {b : K}
    (hb : ∀ s ∈ I, algebraMap S K s * b ∈ (algebraMap S K).range) {s : S'} (hs : s ∈ I.map σ) :
    algebraMap S' K' s * β b ∈ (algebraMap S' K').range := by
  induction hs using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨s, hs, rfl⟩ := hs
    obtain ⟨c, hc⟩ := hb s hs
    exact ⟨σ c, by rw [← h, hc, map_mul, h]⟩
  | zero => simp
  | add s t _ _ hs ht =>
    rw [map_add, add_mul]
    exact add_mem hs ht
  | smul c s _ hs =>
    rw [smul_eq_mul, map_mul, mul_assoc]
    exact mul_mem ⟨c, rfl⟩ hs

/-- Products of powers of the ideals of the graphs divide powers of the ideal of their union. -/
theorem exists_prod_pointDiscIdeal_mul_eq {B : Scheme.{u}} {X S : Over B} {I : Type*} [Fintype I]
    [IsProper X.hom] [IsAffine S.left] (y : I → (S ⟶ X)) (l : I → ℕ) :
    ∃ J N, (∏ i, pointDiscIdeal y i ^ l i) * J = discKer y 0 ^ N := by
  refine ⟨∏ i, pointDiscIdeal y i ^ (∑ j, l j - l i), ∑ j, l j, ?_⟩
  rw [← Finset.prod_mul_distrib, ← LanglandsTheory.prod_pointDiscIdeal_eq, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i hi ↦ by
    rw [← pow_add, Nat.add_sub_cancel' (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi)]

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] {R : Type u} [CommRing R] [Algebra k R]
  {L : Type u} [CommRing L] [HopfAlgebra k L] {A : Type u} [CommRing A] [Algebra k A]
  {B : Type u} [CommRing B] [Algebra k B] {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {Q : SchemeTorsor ((Spec (.of L)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))} {r : ℕ} {d : Fin r → Fin r → L} {g : A →ₐ[k] B}
  {m : Modification A x Q} {m' : Modification B x Q}

/-- Products of powers of the ideals of the points after a change of parameters. -/
theorem map_prod_pointDiscIdeal (hg : g.comp m.map = m'.map) (l : I → ℕ) :
    (∏ i, pointDiscIdeal (paramTuple x m.map) i ^ l i).map
      (discHom (paramTuple_comp (x := x) hg)) =
      ∏ i, pointDiscIdeal (paramTuple x m'.map) i ^ l i := by
  refine (map_prod (Ideal.mapHom _) _ _).trans (Finset.prod_congr rfl fun i _ ↦ ?_)
  exact (map_pow (Ideal.mapHom _) _ _).trans
    (congrArg (· ^ l i) (map_pointDiscIdeal_discHom (paramTuple_comp hg) i))

/-- The change of parameters for torsors on punctured discs and functions on discs. -/
theorem puncturedChange_smul (hg : g.comp m.map = m'.map) (s : discRing (paramTuple x m.map))
    (w : (puncturedTorsor x Q m.map).A) : (puncturedChange x Q hg).toAlgHom (s • w) =
      discHom (paramTuple_comp hg) s • (puncturedChange x Q hg).toAlgHom w := by
  rw [Algebra.smul_def, map_mul, Algebra.smul_def, IsScalarTower.algebraMap_apply
    (discRing (paramTuple x m.map)) (puncturedRing (paramTuple x m.map)),
    (puncturedChange x Q hg).map_algebraMap, puncturedHom_algebraMap]
  exact congrArg (· * _) (IsScalarTower.algebraMap_apply (discRing (paramTuple x m'.map))
    (puncturedRing (paramTuple x m'.map)) _ _).symm

/-- **Inverse images of modifications have no larger poles.** -/
theorem HasPolesLE.of_isPush (hc : FDComod.IsComatrix (k := k) d) {a : I → ℤ}
    (h : HasPolesLE a d m.off) (hp : m.IsPush g m') : HasPolesLE a d m'.off := by
  obtain ⟨v, ψ, hψ, hle⟩ := h
  obtain ⟨v'⟩ := exists_affineRestriction m'.source (discι (paramTuple x m'.map))
  obtain ⟨ψ', hψ'⟩ := exists_isAffineModel m'.off v'
  obtain ⟨hg, n, hn⟩ := hp
  obtain ⟨b, hb⟩ := hψ.exists_change hg n hn hψ'
  let σ := (discHom (paramTuple_comp (x := x) hg)).toRingHom
  let _ : Algebra (discRing (paramTuple x m.map)) (discRing (paramTuple x m'.map)) := σ.toAlgebra
  refine ⟨v', ψ', hψ', fun p q hpq ↦ ?_⟩
  let c := puncturedChange x Q hg
  let F : (Fin r → (puncturedTorsor x Q m.map).A) →ₛₗ[σ] Fin r → (puncturedTorsor x Q m'.map).A :=
    { toFun := fun w ↦ c.toAlgHom ∘ w
      map_add' := fun w w' ↦ funext fun i ↦ map_add c.toAlgHom _ _
      map_smul' := fun s w ↦ funext fun i ↦ puncturedChange_smul hg s (w i) }
  rw [rowsImage_eq_span hc (fun _ ↦ rfl) ψ ψ' b c hb,
    rowsImage_eq_span hc (fun _ ↦ rfl) (discToPunctured x Q m.map) (discToPunctured x Q m'.map)
      (discChange x Q hg) c (puncturedChange_comm x Q hg)]
  have := map_smul_span_image_le F (hle p q hpq)
  rwa [show Ideal.map σ _ = _ from map_prod_pointDiscIdeal hg p,
    show Ideal.map σ _ = _ from map_prod_pointDiscIdeal hg q] at this

/-- **The poles of a modification are seen after injective changes of parameters.** -/
theorem HasPolesLE.of_injective {a : I → ℤ} (h : HasPolesLE a d m'.off) (hp : m.IsPush g m')
    (hg : Function.Injective g) : HasPolesLE a d m.off := by
  obtain ⟨v', ψ', hψ', hle⟩ := h
  obtain ⟨v⟩ := exists_affineRestriction m.source (discι (paramTuple x m.map))
  obtain ⟨ψ, hψ⟩ := exists_isAffineModel m.off v
  obtain ⟨hg', n, hn⟩ := hp
  obtain ⟨b, hb⟩ := hψ.exists_change hg' n hn hψ'
  let c := puncturedChange x Q hg'
  have h₁ : (puncturedHom (paramTuple_comp hg')).comp (IsScalarTower.toAlgHom k
      (discRing (paramTuple x m.map)) (puncturedRing (paramTuple x m.map))) =
      (IsScalarTower.toAlgHom k (discRing (paramTuple x m'.map))
        (puncturedRing (paramTuple x m'.map))).comp (discHom (paramTuple_comp hg')) :=
    AlgHom.ext fun s ↦ puncturedHom_algebraMap (paramTuple_comp hg') s
  refine ⟨v, ψ, hψ, fun p l hpl u hu ↦ ?_⟩
  have h₃ : c.toAlgHom ∘ u ∈ (∏ i, pointDiscIdeal (paramTuple x m'.map) i ^ p i) •
      (discToPunctured x Q m'.map).rowsImage d := by
    rw [← map_prod_pointDiscIdeal hg']
    refine Submodule.smul_induction_on (p := fun u ↦ c.toAlgHom ∘ u ∈ _) hu (fun s hs w hw ↦ ?_)
      fun w w' hw hw' ↦ ?_
    · obtain ⟨w, hw, rfl⟩ := hw
      rw [show c.toAlgHom ∘ (s • _) = discHom (paramTuple_comp hg') s • _ from
        funext fun i ↦ puncturedChange_smul hg' s _]
      exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ hs) ⟨_,
        (discChange x Q hg').comp_mem_rows hw, funext fun i ↦ puncturedChange_comm x Q hg' (w i)⟩
    · rw [show c.toAlgHom ∘ (w + w') = c.toAlgHom ∘ w + c.toAlgHom ∘ w' from
        funext fun i ↦ map_add c.toAlgHom _ _]
      exact add_mem hw hw'
  have hI := isBandIdeal_discKer (paramTuple x m.map)
  obtain ⟨J, N, hJ⟩ := exists_prod_pointDiscIdeal_mul_eq (paramTuple x m.map) l
  obtain ⟨_, t, q, ht, hq, h₂⟩ := hI.exists_inverse_family N
  rw [← hJ] at ht hq
  refine mem_smul_of_forall_smul_mem ht hq h₂ fun q hq ↦
    mem_rowsImage_of_mem_rows hI.injective ?_ fun i ↦
      mem_range_of_map_mem_range h₁
        (fun c hc ↦ mem_range_of_puncturedHom_mem_range hg (paramTuple_comp hg') hc)
        (AlgHom.ext fun a ↦ (hb a).symm) ?_
  · obtain ⟨w, hw, hwu⟩ := Submodule.smul_le_right hu
    exact hwu ▸ Submodule.smul_mem _ q ((discToPunctured x Q m.map).comp_mem_rows hw)
  · have h₄ (s) (hs : s ∈ ∏ i, pointDiscIdeal (paramTuple x m'.map) i ^ l i) :=
      algebraMap_mul_mem_range_of_mem_map (puncturedHom_algebraMap (paramTuple_comp hg')) hq
        (map_prod_pointDiscIdeal hg' l ▸ hs)
    obtain ⟨w, -, hw⟩ := smul_mem_of_mem_smul h₄ (hle p l hpl h₃)
    refine ⟨w i, (congrFun hw i).trans ((Algebra.smul_def _ _).trans ?_)⟩
    exact (congrArg (· * _) (c.map_algebraMap q).symm).trans
      ((map_mul c.toAlgHom _ _).symm.trans (congrArg _ (Algebra.smul_def q (u i)).symm))

/-- **The bound of a modification by a lattice is seen after injective changes of parameters.** -/
theorem ContainsLattice.of_injective (h : ContainsLattice d m'.off) (hp : m.IsPush g m')
    (hg : Function.Injective g) : ContainsLattice d m.off :=
  hasPolesLE_zero_iff.1 ((hasPolesLE_zero_iff.2 h).of_injective hp hg)

end MainEquivalence
