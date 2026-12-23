/-
A small isotopy keeps the irreducible classes of one handlebody away from the corner of the sweep.
-/
import Canon.Lemmas.Walker.Passage.MovedRestriction
import Canon.Lemmas.Walker.Perturbation.Proofs.Transverse
import Canon.Lemmas.Walker.Sweep.CentralTwist
import Canon.Lemmas.Walker.Sweep.Moebius

/-!
# Avoiding the corner of the sweep

Let `a`, `b` be standard generators of the group of a closed surface of genus `g`.  The irreducible
classes with central values on one handle and with `b k = 1` on the others come from a free group on
`g - 1` letters, so they form a manifold of dimension `3 g - 6`.  In general position a manifold of
dimension `3 g - 3` does not meet it.

## Main definitions

* `ComparisonTheorems.Walker.Sweep.corner a b i u v`: the irreducible classes with the values `u` and `v`
  on the handle `i` and the value `1` at every other `b k`.

## Main results

* `ComparisonTheorems.Walker.Sweep.exists_isStratifiedIsotopy_corner`: an isotopy moves a manifold of
  classes out of the corner.
* `ComparisonTheorems.Walker.Sweep.exists_isStratifiedIsotopy_forall_not_corner`: the same for the
  representations that come from a handlebody.
-/

open Function Matrix Set
open SU2Rep hiding IsIrreducible
open scoped ContDiff Manifold

noncomputable section

universe w

namespace ComparisonTheorems.Walker.Sweep

variable {Γ : Type*} [Group Γ] {g : ℕ} {a b : Fin g → Γ} {i : Fin g}
  {u v : specialUnitaryGroup (Fin 2) ℂ}

/-- The classes of the irreducible representations with the values `u` and `v` on the handle `i` and
with the value `1` at `b k` for every other handle `k`. -/
def corner (a b : Fin g → Γ) (i : Fin g) (u v : specialUnitaryGroup (Fin 2) ℂ) :
    Set (irreducibleLocus Γ) :=
  {x | ∃ ρ, RepSpace.mk ρ = x.1 ∧ ρ (a i) = u ∧ ρ (b i) = v ∧ ∀ k ≠ i, ρ (b k) = 1}

/-- A tuple whose handles have trivial commutators satisfies the relation of the surface group. -/
theorem relator_eq_one_of_commute {H : Type*} [Group H] {x : Fin g × Fin 2 → H}
    (hx : ∀ k, Commute (x (k, 0)) (x (k, 1))) (n : ℕ) : WittenVolume.relator x n = 1 := by
  have h : WittenVolume.handle x = fun _ => 1 := funext fun k => by
    simp [WittenVolume.handle, (hx k).eq]
  rw [WittenVolume.relator, h, List.ofFn_const]
  simp [List.take_replicate]

/-- The elements `1` and `-1` of `SU(2)` are values of the character of the torus. -/
theorem exists_torusSU2_eq (hu : u = 1 ∨ u = negOne) :
    ∃ z : Circle, z ^ 2 = 1 ∧ Gauge.torusSU2 z = u := by
  rcases hu with rfl | rfl
  · exact ⟨1, one_pow 2, map_one _⟩
  · refine ⟨-1, by simp, Subtype.ext ?_⟩
    rw [coe_negOne, Gauge.coe_torusSU2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- There is a character with values `1` and `-1` with given values on one handle and trivial on the
others. -/
theorem exists_centralCharacter (hab : IsStandardGenerators a b) (i : Fin g)
    (hu : u = 1 ∨ u = negOne) (hv : v = 1 ∨ v = negOne) :
    ∃ ε : Γ →* Circle, ε ^ 2 = 1 ∧
      abelianRep ε ∘ standardTuple a b = standardTuple (update 1 i u) (update 1 i v) := by
  obtain ⟨z, hz, rfl⟩ := exists_torusSU2_eq hu
  obtain ⟨w, hw, rfl⟩ := exists_torusSU2_eq hv
  obtain ⟨ε, hε⟩ := hab.exists_hom_of_relator
    (x := standardTuple (update (1 : Fin g → Circle) i z) (update (1 : Fin g → Circle) i w))
    (relator_eq_one_of_commute (fun k => Commute.all _ _) g)
  refine ⟨ε, hab.hom_ext_tuple (funext fun ⟨k, l⟩ => ?_), funext fun ⟨k, l⟩ => ?_⟩
  · change ε (standardTuple a b (k, l)) ^ 2 = 1
    rw [show ε (standardTuple a b (k, l)) = _ from congrFun hε (k, l)]
    rcases eq_or_ne k i with rfl | hk <;> fin_cases l <;> simp [*]
  · change Gauge.torusSU2 (ε (standardTuple a b (k, l))) = _
    rw [show ε (standardTuple a b (k, l)) = _ from congrFun hε (k, l)]
    rcases eq_or_ne k i with rfl | hk <;> fin_cases l <;> simp [*]

/-- **The corner comes from a free group on `g - 1` letters.** -/
theorem exists_range_eq_corner {G : Type*} [Group G] {m n : ℕ} [HasTraceCharts G m]
    [HasTraceCharts Γ n] (hG : HasTangentCharts G m) (x : FreeGroupBasis {k // k ≠ i} G)
    (hab : IsStandardGenerators a b) (hu : u = 1 ∨ u = negOne) (hv : v = 1 ∨ v = negOne) :
    ∃ r : irreducibleLocus G → irreducibleLocus Γ,
      ContMDiff (𝓡 m) (𝓡 n) ∞ r ∧ IsProperMap r ∧ range r = corner a b i u v := by
  classical
  have := t2Space_repSpace (Γ := Γ)
  have := Manifold.locallyCompact_of_finiteDimensional (M := irreducibleLocus Γ) (𝓡 n)
  obtain ⟨ε, hε, hεuv⟩ := exists_centralCharacter hab i hu hv
  -- the letters at the generators `a k`
  let y : Fin g → G := fun k => if h : k = i then 1 else x ⟨k, h⟩
  obtain ⟨q, hq⟩ := hab.exists_hom_of_relator (x := standardTuple y 1)
    (relator_eq_one_of_commute (fun k => Commute.one_right _) g)
  have hqs : Surjective q := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← closure_range_freeGroupBasis x, Subgroup.closure_le]
    rintro _ ⟨⟨k, hk⟩, rfl⟩
    exact ⟨a k, (congrFun hq (k, 0)).trans (dif_neg hk)⟩
  have hs : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G)
      (F : ℝ × (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ F ∧
        ∀ (t : ℝ) (σ : G →* specialUnitaryGroup (Fin 2) ℂ), F (t, fun i p q => (σ (δ i)).1 p q) =
          fun p r => (centralMul hε (σ.comp q) γ).1 p r := fun γ => by
    refine ⟨1, fun _ => q γ, fun z => (ε γ : ℂ) • z.2 0,
      ((contDiff_apply ℝ (Fin 2 → Fin 2 → ℂ) (0 : Fin 1)).comp contDiff_snd).const_smul _,
      fun _ σ => ?_⟩
    funext p r
    rw [coe_centralMul_apply]
    rfl
  obtain ⟨R, hR⟩ := exists_classFamily
    (f := fun (_ : ℝ) (σ : G →* specialUnitaryGroup (Fin 2) ℂ) => centralMul hε (σ.comp q))
    (fun _ k σ => centralMul_conj hε k (σ.comp q)) fun _ σ hσ =>
      (isIrreducible_centralMul_iff hε).2 (isIrreducible_comp_of_surjective hσ hqs)
  have hRs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡 n) ∞ R := contMDiff_classes hG hs hR
  refine ⟨fun x => R (0, x), hRs.comp (contMDiff_const.prodMk contMDiff_id),
    isProperMap_of_isCompact_setOf hRs.continuous (fun S hS => isCompact_setOf_mem_of_family
      (continuous_of_smoothFamily hs) (fun _ σ h => isIrreducible_of_comp
        ((isIrreducible_centralMul_iff hε).1 h)) hR isCompact_singleton hS) (mem_singleton 0),
    Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨⟨_, σ, rfl, hσ⟩, rfl⟩
    have h : ∀ s, centralMul hε (σ.comp q) (standardTuple a b s) =
        standardTuple (update 1 i u) (update 1 i v) s * σ (standardTuple y 1 s) := fun s =>
      congrArg₂ (· * σ ·) (congrFun hεuv s) (congrFun hq s)
    refine ⟨_, (hR 0 σ _).symm, (h (i, 0)).trans ?_, (h (i, 1)).trans ?_, fun k hk =>
      (h (k, 1)).trans ?_⟩ <;> simp [y, *]
  rintro ⟨_, hρ⟩ ⟨ρ, rfl, hai, hbi, hbk⟩
  have e : ρ = centralMul hε ((x.lift fun k => ρ (a k)).comp q) := by
    refine hab.hom_ext_tuple (funext fun ⟨k, l⟩ => ?_)
    change ρ (standardTuple a b (k, l)) = abelianRep ε (standardTuple a b (k, l)) *
      x.lift (fun k => ρ (a k)) (q (standardTuple a b (k, l)))
    rw [show abelianRep ε (standardTuple a b (k, l)) = _ from congrFun hεuv (k, l),
      show q (standardTuple a b (k, l)) = _ from congrFun hq (k, l)]
    rcases eq_or_ne k i with rfl | hk <;> fin_cases l <;> simp [y, *]
  have hσ : SU2Rep.IsIrreducible (x.lift fun k => ρ (a k)) := isIrreducible_of_comp
    ((isIrreducible_centralMul_iff hε).1 (e ▸ mk_mem_irreducibleLocus_iff.1 hρ))
  exact ⟨⟨_, _, rfl, hσ⟩, Subtype.ext ((hR 0 _ _).trans (congrArg RepSpace.mk e.symm))⟩

/-- General position with respect to a family of maps and one map more. -/
theorem exists_isStratifiedIsotopy_transverse_option (hab : IsStandardGenerators a b)
    [HasTraceCharts Γ (6 * g - 6)] {ι : Type*} [Finite ι] {m p : ℕ} {n : ι → ℕ}
    {A : Type*} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin m)) A]
    [IsManifold (𝓡 m) ∞ A] {C : Type w} [tC : TopologicalSpace C]
    [cC : ChartedSpace (EuclideanSpace ℝ (Fin p)) C] [mC : IsManifold (𝓡 p) ∞ C]
    {B : ι → Type w} [tB : ∀ l, TopologicalSpace (B l)]
    [cB : ∀ l, ChartedSpace (EuclideanSpace ℝ (Fin (n l))) (B l)]
    [mB : ∀ l, IsManifold (𝓡 (n l)) ∞ (B l)]
    {f : A → irreducibleLocus Γ} {r : C → irreducibleLocus Γ} {k : ∀ l, B l → irreducibleLocus Γ}
    (hf : ContMDiff (𝓡 m) (𝓡 (6 * g - 6)) ∞ f) (hr : ContMDiff (𝓡 p) (𝓡 (6 * g - 6)) ∞ r)
    (hk : ∀ l, ContMDiff (𝓡 (n l)) (𝓡 (6 * g - 6)) ∞ (k l)) (hfp : IsProperMap f)
    (hrp : IsProperMap r) (hkp : ∀ l, IsProperMap (k l))
    (hrc : IsCompact {q : A × C | f q.1 = r q.2})
    (hc : ∀ l, IsCompact {q : A × B l | f q.1 = k l q.2}) :
    ∃ (Ψ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ))
      (ψ : ℝ → irreducibleLocus Γ ≃ₘ⟮𝓡 (6 * g - 6), 𝓡 (6 * g - 6)⟯ irreducibleLocus Γ),
      IsStratifiedIsotopy Ψ ∧ Manifold.IsCompactlySupportedIsotopy (𝓡 (6 * g - 6)) ψ ∧
      (∀ ρ (hρ : RepSpace.mk ρ ∈ irreducibleLocus Γ),
        RepSpace.mk (Ψ 1 ρ) = ψ 1 ⟨RepSpace.mk ρ, hρ⟩) ∧
      FixesNearReducible Ψ ∧
      Manifold.Transverse (𝓡 m) (𝓡 p) (𝓡 (6 * g - 6)) (ψ 1 ∘ f) r ∧
      ∀ l, Manifold.Transverse (𝓡 m) (𝓡 (n l)) (𝓡 (6 * g - 6)) (ψ 1 ∘ f) (k l) := by
  let _ : ∀ o : Option ι, TopologicalSpace (o.elim C B)
    | none => tC
    | some l => tB l
  let _ : ∀ o : Option ι, ChartedSpace (EuclideanSpace ℝ (Fin (o.elim p n))) (o.elim C B)
    | none => cC
    | some l => cB l
  have : ∀ o : Option ι, IsManifold (𝓡 (o.elim p n)) ∞ (o.elim C B)
    | none => mC
    | some l => mB l
  let k' : ∀ o : Option ι, o.elim C B → irreducibleLocus Γ
    | none => r
    | some l => k l
  obtain ⟨Ψ, ψ, hΨ, hψ, hΨψ, hfix, ht⟩ := exists_isStratifiedIsotopy_transverse hab (k := k')
    (n := fun o => o.elim p n) hf
    (fun | none => hr | some l => hk l) hfp (fun | none => hrp | some l => hkp l)
    (fun | none => hrc | some l => hc l)
  exact ⟨Ψ, ψ, hΨ, hψ, hΨψ, hfix, ht none, fun l => ht (some l)⟩

/-- **Avoiding the corner.**  Let the classes in the image of `f` meet those in the image of each
`k l` in a compact set, and let one of the `k l` cover the corner.  A stratified isotopy that fixes
the representations near the reducible ones makes `f` transverse to all the `k l` and moves its
image out of the corner. -/
theorem exists_isStratifiedIsotopy_corner (hab : IsStandardGenerators a b)
    [HasTraceCharts Γ (6 * g - 6)] (i : Fin g) (hu : u = 1 ∨ u = negOne) (hv : v = 1 ∨ v = negOne)
    {ι : Type*} [Finite ι] {m : ℕ} (hm : m < 3 * g) {n : ι → ℕ}
    {A : Type*} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin m)) A]
    [IsManifold (𝓡 m) ∞ A] {B : ι → Type w} [∀ l, TopologicalSpace (B l)]
    [∀ l, ChartedSpace (EuclideanSpace ℝ (Fin (n l))) (B l)] [∀ l, IsManifold (𝓡 (n l)) ∞ (B l)]
    {f : A → irreducibleLocus Γ} {k : ∀ l, B l → irreducibleLocus Γ}
    (hf : ContMDiff (𝓡 m) (𝓡 (6 * g - 6)) ∞ f)
    (hk : ∀ l, ContMDiff (𝓡 (n l)) (𝓡 (6 * g - 6)) ∞ (k l)) (hfp : IsProperMap f)
    (hkp : ∀ l, IsProperMap (k l)) (hc : ∀ l, IsCompact {p : A × B l | f p.1 = k l p.2})
    {l₀ : ι} (hl₀ : corner a b i u v ⊆ range (k l₀)) :
    ∃ (Ψ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ))
      (ψ : ℝ → irreducibleLocus Γ ≃ₘ⟮𝓡 (6 * g - 6), 𝓡 (6 * g - 6)⟯ irreducibleLocus Γ),
      IsStratifiedIsotopy Ψ ∧ Manifold.IsCompactlySupportedIsotopy (𝓡 (6 * g - 6)) ψ ∧
      (∀ ρ (hρ : RepSpace.mk ρ ∈ irreducibleLocus Γ),
        RepSpace.mk (Ψ 1 ρ) = ψ 1 ⟨RepSpace.mk ρ, hρ⟩) ∧
      FixesNearReducible Ψ ∧
      (∀ l, Manifold.Transverse (𝓡 m) (𝓡 (n l)) (𝓡 (6 * g - 6)) (ψ 1 ∘ f) (k l)) ∧
      ∀ x, ψ 1 (f x) ∉ corner a b i u v := by
  have := t2Space_repSpace (Γ := Γ)
  -- the manifold that covers the corner
  let G := FreeGroup (ULift.{w} {k // k ≠ i})
  let x : FreeGroupBasis {k // k ≠ i} G := (FreeGroupBasis.ofFreeGroup _).reindex Equiv.ulift
  let x' : FreeGroupBasis (Fin (g - 1)) G := x.reindex (Fintype.equivFinOfCardEq (by simp))
  have : HasTraceCharts G (3 * (g - 1) - 3) := hasTraceCharts_of_freeGroupBasis_fin x'
  obtain ⟨r, hr, hrp, hrc⟩ := exists_range_eq_corner (n := 6 * g - 6)
    (hasTangentCharts_of_freeGroupBasis x') x hab hu hv
  have hrK : IsCompact {p : A × irreducibleLocus G | f p.1 = r p.2} := by
    have hX : IsCompact (Prod.fst '' {p : A × B l₀ | f p.1 = k l₀ p.2}) :=
      (hc l₀).image continuous_fst
    refine (hX.prod (hrp.isCompact_preimage (hX.image hf.continuous))).of_isClosed_subset
      (isClosed_eq (hf.continuous.comp continuous_fst) (hr.continuous.comp continuous_snd)) ?_
    rintro ⟨p, y⟩ (hp : f p = r y)
    obtain ⟨z, hz⟩ := hl₀ (hrc ▸ mem_range_self y)
    have hpX : p ∈ Prod.fst '' {p : A × B l₀ | f p.1 = k l₀ p.2} := ⟨(p, z), hp.trans hz.symm, rfl⟩
    exact ⟨hpX, p, hpX, hp⟩
  obtain ⟨Ψ, ψ, hΨ, hψ, hΨψ, hfix, ht, ht'⟩ :=
    exists_isStratifiedIsotopy_transverse_option hab hf hr hk hfp hrp hkp hrK hc
  refine ⟨Ψ, ψ, hΨ, hψ, hΨψ, hfix, ht', fun p hp => ?_⟩
  obtain ⟨y, hy⟩ := hrc.symm ▸ hp
  have hd := LinearMap.finrank_le_finrank_of_surjective (ht p y hy.symm)
  rw [Module.finrank_prod] at hd
  simp only [finrank_euclideanSpace, Fintype.card_fin] at hd
  have hg : ¬g - 1 ≤ 1 := fun hg => by
    obtain ⟨_, σ, rfl, hσ⟩ := y
    exact Casson.not_isIrreducible_of_basis_le_one x' hg σ hσ
  omega

/-- **A handlebody out of the corner.**  After a further isotopy, away from the reducible
representations, no irreducible representation on the side of the moved handlebody has the values
`u` and `v` on the handle `i` and the value `1` at the other `b k`. -/
theorem exists_isStratifiedIsotopy_forall_not_corner (hab : IsStandardGenerators a b)
    {G : Type*} [Group G] [HasTraceCharts G (3 * g - 3)] [HasTraceCharts Γ (6 * g - 6)]
    (x : FreeGroupBasis (Fin g) G) {j : Γ →* G} (hj : Surjective j)
    {Φ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)} (hΦ : IsStratifiedIsotopy Φ)
    {r : irreducibleLocus G → irreducibleLocus Γ} (hr : IsMovedRestriction j (Φ 1) r)
    (i : Fin g) (hu : u = 1 ∨ u = negOne) (hv : v = 1 ∨ v = negOne)
    {ι : Type*} [Finite ι] {n : ι → ℕ} {B : ι → Type w} [∀ l, TopologicalSpace (B l)]
    [∀ l, ChartedSpace (EuclideanSpace ℝ (Fin (n l))) (B l)] [∀ l, IsManifold (𝓡 (n l)) ∞ (B l)]
    {k : ∀ l, B l → irreducibleLocus Γ} (hk : ∀ l, ContMDiff (𝓡 (n l)) (𝓡 (6 * g - 6)) ∞ (k l))
    (hkp : ∀ l, IsProperMap (k l))
    (hc : ∀ l, IsCompact {p : irreducibleLocus G × B l | r p.1 = k l p.2})
    {l₀ : ι} (hl₀ : corner a b i u v ⊆ range (k l₀)) :
    ∃ (Ψ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ))
      (ψ : ℝ → irreducibleLocus Γ ≃ₘ⟮𝓡 (6 * g - 6), 𝓡 (6 * g - 6)⟯ irreducibleLocus Γ),
      IsStratifiedIsotopy Ψ ∧ FixesNearReducible Ψ ∧
      Manifold.IsCompactlySupportedIsotopy (𝓡 (6 * g - 6)) ψ ∧
      IsMovedRestriction j (Ψ 1 * Φ 1) (ψ 1 ∘ r) ∧
      (∀ l, Manifold.Transverse (𝓡 (3 * g - 3)) (𝓡 (n l)) (𝓡 (6 * g - 6)) (ψ 1 ∘ r) (k l)) ∧
      ∀ σ : G →* specialUnitaryGroup (Fin 2) ℂ, SU2Rep.IsIrreducible σ →
        Ψ 1 (Φ 1 (σ.comp j)) (a i) = u → Ψ 1 (Φ 1 (σ.comp j)) (b i) = v →
          ∃ k ≠ i, Ψ 1 (Φ 1 (σ.comp j)) (b k) ≠ 1 := by
  have hs := hr.contMDiff_and_isProperMap (m := 3 * g - 3) (n := 6 * g - 6) hΦ hj
    (hasTangentCharts_of_freeGroupBasis x)
  obtain ⟨Ψ, ψ, hΨ, hψ, hΨψ, hfix, ht, hcorner⟩ := exists_isStratifiedIsotopy_corner hab i hu hv
    (m := 3 * g - 3) (by have := i.pos; omega) hs.1 hk hs.2 hkp hc hl₀
  refine ⟨Ψ, ψ, hΨ, hfix, hψ, hr.mul hΨψ, ht, fun σ hσ hai hbi => ?_⟩
  by_contra! hbk
  exact hcorner ⟨RepSpace.mk σ, σ, rfl, hσ⟩ ⟨_, (hr.mul hΨψ σ _).symm, hai, hbi, hbk⟩

end ComparisonTheorems.Walker.Sweep
