/-
The Euler characteristic of a surface less a half-open annulus.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Manifold.CircleProdEuler
import Canon.Lemmas.FurtherProofs.ContactClass.LegendrianPage.BouquetEuler
import Canon.Lemmas.Surface.PlanarPoint
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Surfaces less a half-open annulus

A closed subset of a surface that is a half-open annulus, such as a collar of a missing boundary
circle, may be removed without a change of the Euler characteristic.

## Main results

* `AlgebraicTopology.IsHomologyFinite.left_of_disjoint`: one of two disjoint open parts.
* `Surface.lowersEuler_halfOpenAnnulus`
-/

open Set Function Topology AlgebraicTopology

noncomputable section

/-- **The Euler characteristic of one of two disjoint open parts.** -/
theorem AlgebraicTopology.IsHomologyFinite.left_of_disjoint {X : Type} [TopologicalSpace X]
    {N N' : ℕ} (hX : IsHomologyFinite X N) {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = univ) (hd : Disjoint U V) (fV : IsHomologyFinite V N') :
    IsHomologyFinite U N ∧
      eulerCharacteristic U = eulerCharacteristic X - eulerCharacteristic V := by
  have hc : interior U ∪ interior V = univ := by rw [hU.interior_eq, hV.interior_eq, hUV]
  have : IsEmpty ↥(U ∩ V) := ⟨fun x => disjoint_left.1 hd x.2.1 x.2.2⟩
  have fI (n : ℕ) : IsHomologyFinite ↥(U ∩ V) n := isHomologyFinite_of_isEmpty.mono (Nat.zero_le n)
  have fU := IsHomologyFinite.left_of_cover hc hX (fI N)
  refine ⟨fU, ?_⟩
  have h := (IsHomologyFinite.of_cover U V hc (fU.mono (le_max_left N N'))
    (fV.mono (le_max_right N N')) (fI _)).2
  rw [eulerCharacteristic_of_isEmpty (X := ↥(U ∩ V))] at h
  omega

namespace Surface

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]

omit [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] in
private theorem exists_chart {H : Type*} [TopologicalSpace H] [ChartedSpace H X] (x : X) :
    ∃ φ : OpenPartialHomeomorph X H, x ∈ φ.source := ⟨chartAt H x, mem_chart_source H x⟩

/-- A closed curve parametrised by the circle does not count. -/
theorem lowersEuler_circle {N : ℕ} (hX : IsHomologyFinite X N) {c : Circle → X} (hc : Continuous c)
    (hi : Injective c) : LowersEuler (range c) 0 := by
  have h := lowersEuler_loop hX (γ := fun t => c (Circle.exp (2 * Real.pi * t))) (by fun_prop)
    (by simp) fun u hu v hv h => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hi h)
      have h1 : u = v + m := by
        refine mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) ?_
        linear_combination hm
      have h2 : |(m : ℝ)| < 1 := abs_lt.2 ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩
      have h3 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
      simpa [h3] using h1
  have hp : Periodic (fun t => c (Circle.exp (2 * Real.pi * t))) 1 := fun t => by
    simp only [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi]
  have h4 := hp.image_Icc one_pos 0
  rw [zero_add] at h4
  rw [h4] at h
  convert h
  refine Subset.antisymm ?_ (range_subset_iff.2 fun t => mem_range_self _)
  rintro _ ⟨z, rfl⟩
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  exact ⟨t / (2 * Real.pi), by simp only [mul_div_cancel₀ _ Real.two_pi_pos.ne']⟩

/-- **A half-open annulus**, closed in a surface, does not count. -/
theorem lowersEuler_halfOpenAnnulus {N : ℕ} (hX : IsHomologyFinite X N) {κ : Circle × ℝ → X}
    (hκ : ContinuousOn κ (univ ×ˢ Ici 0)) (hi : InjOn κ (univ ×ˢ Ici 0))
    (hcl : IsClosed (κ '' (univ ×ˢ Ici 0))) : LowersEuler (κ '' (univ ×ˢ Ici 0)) 0 := by
  set C := κ '' (univ ×ˢ Ici 0)
  have h0 (z : Circle) : (z, (0 : ℝ)) ∈ (univ ×ˢ Ici 0 : Set (Circle × ℝ)) :=
    ⟨trivial, self_mem_Ici⟩
  -- the edge of the annulus
  have hc := lowersEuler_circle hX (c := fun z => κ (z, 0))
    (hκ.comp_continuous (by fun_prop) h0) fun z w h => (Prod.ext_iff.1 (hi (h0 z) (h0 w) h)).1
  set L : Set X := range fun z => κ (z, 0)
  have hLC : L ⊆ C := range_subset_iff.2 fun z => ⟨_, h0 z, rfl⟩
  obtain ⟨N', fL⟩ := hc.exists_isHomologyFinite
  -- the rest of the annulus
  have he (p : Circle × ℝ) : (p.1, Real.exp p.2) ∈ (univ ×ˢ Ici 0 : Set (Circle × ℝ)) :=
    ⟨trivial, (Real.exp_pos _).le⟩
  let ψ : Circle × ℝ → ↥Lᶜ := fun p => ⟨κ (p.1, Real.exp p.2), by
    rintro ⟨z, hz⟩
    exact (Real.exp_pos p.2).ne (Prod.ext_iff.1 (hi (h0 z) (he p) hz)).2⟩
  have hψ : IsOpenEmbedding ψ := by
    have h1 : Continuous ψ := (hκ.comp_continuous (by fun_prop) he).subtype_mk _
    have h2 : Injective ψ := fun p q h => by
      have h3 := Prod.ext_iff.1 (hi (he p) (he q) (congrArg Subtype.val h))
      exact Prod.ext h3.1 (Real.exp_injective h3.2)
    have h3 : IsOpenMap ψ := Brouwer.isOpenMap_of_continuous_of_injective
      (E := EuclideanSpace ℝ (Fin 1) × ℝ) (F := EuclideanSpace ℝ (Fin 2)) (by simp) continuous_id
      injective_id
      (exists_chart (H := ModelProd (EuclideanSpace ℝ (Fin 1)) ℝ))
      (fun q => (isPlanarAt_subtype_iff hc.isClosed.isOpen_compl).1 ⟨chartAt _ q.1,
        mem_chart_source _ q.1⟩) h1 h2
    exact .of_continuous_injective_isOpenMap h1 h2 h3
  have hr : range ψ = {x | x.1 ∈ C} := by
    refine Subset.antisymm (range_subset_iff.2 fun p => ⟨_, he p, rfl⟩) ?_
    rintro ⟨_, hx⟩ ⟨⟨z, s⟩, ⟨-, hs⟩, rfl⟩
    have h1 : 0 < s := lt_of_le_of_ne hs fun h => hx ⟨z, by rw [h]⟩
    exact ⟨(z, Real.log s), Subtype.ext (by simp only [ψ, Real.exp_log h1])⟩
  obtain ⟨fR, hR⟩ := Manifold.eulerCharacteristic_circle_prod_eq_zero
    (isHomologyFinite_of_contractibleSpace (X := ℝ))
  have hV := hψ.isOpen_range
  have fV := fR.of_homeomorph hψ.isEmbedding.toHomeomorph
  rw [eulerCharacteristic_eq_of_homeomorph hψ.isEmbedding.toHomeomorph] at hR
  rw [hr] at hV fV hR
  obtain ⟨fU, hU⟩ := fL.left_of_disjoint (U := {x | x.1 ∉ C}) (V := {x | x.1 ∈ C})
    (hcl.isOpen_compl.preimage continuous_subtype_val) hV (Set.ext fun x => by simp [em'])
    (disjoint_left.2 fun _ h => h) fV
  let e : ↥{x : ↥Lᶜ | x.1 ∉ C} ≃ₜ ↥Cᶜ :=
    SingularHomology.subspaceHomeomorph _ (compl_subset_compl.2 hLC) fun _ => Iff.rfl
  refine ⟨hcl, ⟨N', fU.of_homeomorph e⟩, ?_⟩
  rw [← eulerCharacteristic_eq_of_homeomorph e, hU, hR, hc.eq, sub_zero]

/-- **A line with its ends on a closed set** of a surface raises the Euler characteristic by one,
whether its ends are different or not. -/
theorem LowersEuler.union_line {N : ℕ} (hX : IsHomologyFinite X N) {K : Set X} {a : ℤ}
    (hK : LowersEuler K a) {l : ℝ → X} (hl : ContinuousOn l (Icc (-1) 1))
    (hi : InjOn l (Ioc (-1) 1)) (hi' : InjOn l (Ico (-1) 1))
    (hlK : ∀ t ∈ Icc (-1 : ℝ) 1, l t ∈ K ↔ t = 1 ∨ t = -1) :
    LowersEuler (K ∪ l '' Icc (-1) 1) (a - 1) := by
  have h1 : LowersEuler (l '' Icc 0 1) 1 := lowersEuler_arc hX zero_lt_one
    (hl.mono (Icc_subset_Icc_left (by norm_num)))
    (hi.mono (Icc_subset_Ioc_iff zero_le_one |>.2 ⟨neg_one_lt_zero, le_rfl⟩))
  have h2 : LowersEuler (l '' Icc (-1) 0) 1 := lowersEuler_arc hX neg_one_lt_zero
    (hl.mono (Icc_subset_Icc_right zero_le_one)) (hi'.mono (Icc_subset_Ico_iff (by norm_num) |>.2
      ⟨le_rfl, zero_lt_one⟩))
  have h3 : K ∩ l '' Icc 0 1 = {l 1} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2
      ⟨(hlK 1 (by norm_num)).2 (.inl rfl), 1, by norm_num, rfl⟩)
    rintro _ ⟨hx, t, ht, rfl⟩
    rcases (hlK t ⟨by linarith [ht.1], ht.2⟩).1 hx with rfl | rfl
    exacts [rfl, absurd ht.1 (by norm_num)]
  have h4 : (K ∪ l '' Icc 0 1) ∩ l '' Icc (-1) 0 = {l (-1)} ∪ {l 0} := by
    refine Subset.antisymm ?_ ?_
    rotate_left
    · rintro _ (rfl | rfl)
      exacts [⟨.inl ((hlK (-1) (by norm_num)).2 (.inr rfl)), -1, by norm_num, rfl⟩,
        ⟨.inr ⟨0, by norm_num, rfl⟩, 0, by norm_num, rfl⟩]
    rintro _ ⟨hx, t, ht, rfl⟩
    rcases ht.1.eq_or_lt with rfl | h
    · exact .inl rfl
    refine .inr (congrArg l ?_)
    rcases hx with hx | ⟨s, hs, hst⟩
    · rcases (hlK t ⟨ht.1, by linarith [ht.2]⟩).1 hx with rfl | rfl
      exacts [absurd ht.2 (by norm_num), absurd h (lt_irrefl _)]
    · have := hi ⟨by linarith [hs.1], hs.2⟩ ⟨h, by linarith [ht.2]⟩ hst
      exact le_antisymm ht.2 (this ▸ hs.1)
  have h5 : ({l (-1)} : Set X) ∩ {l 0} = ∅ := by
    rw [singleton_inter_eq_empty, mem_singleton_iff]
    intro h
    have := (hlK 0 (by norm_num)).1 (h ▸ (hlK (-1) (by norm_num)).2 (.inr rfl))
    norm_num at this
  have h6 := (hK.union h1 (h3 ▸ lowersEuler_singleton hX _)).union h2 (h4 ▸
    (lowersEuler_singleton hX (l (-1))).union (lowersEuler_singleton hX (l 0))
      (h5 ▸ lowersEuler_empty hX))
  rw [union_assoc, ← image_union, union_comm (Icc 0 1), Icc_union_Icc_eq_Icc (by norm_num)
    (by norm_num)] at h6
  convert h6 using 1
  ring

/-- **A space made of two disjoint open pieces** has the sum of their Euler characteristics. -/
theorem eulerCharacteristic_of_isCompl {W A B : Type} [TopologicalSpace W] [TopologicalSpace A]
    [TopologicalSpace B] {N N' : ℕ} (hW : IsHomologyFinite W N) (hB : IsHomologyFinite B N')
    {f : A → W} {g : B → W} (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (h : IsCompl (range f) (range g)) :
    eulerCharacteristic W = eulerCharacteristic A + eulerCharacteristic B := by
  have h1 := (hW.left_of_disjoint hf.isOpen_range hg.isOpen_range h.sup_eq_top h.disjoint
    (hB.of_homeomorph hg.isEmbedding.toHomeomorph)).2
  rw [← eulerCharacteristic_eq_of_homeomorph hf.isEmbedding.toHomeomorph,
    ← eulerCharacteristic_eq_of_homeomorph hg.isEmbedding.toHomeomorph] at h1
  omega

end Surface
