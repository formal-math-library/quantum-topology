/-
Cycles of triangles modulo an infinite cyclic and modulo a free abelian group of rank two.
-/
import Canon.Lemmas.TorusTheorem.Frame
import Canon.Lemmas.TorusTheorem.Homology.Levels
import Mathlib.Tactic.Abel

/-!
# Cycles modulo free abelian groups

A lifted complex is acyclic up to dimension two. Hence a cycle of triangles modulo an infinite
cyclic group bounds. Modulo a free abelian group of rank two with a frame `a`, `b`, a cycle lifts to
a chain with boundary `(1 - b) y + (1 - a) w`, where `y` has boundary `(1 - a) x`; the total of
the coefficients of `x` is the degree of the cycle. Exactly the cycles of degree zero bound, every
degree occurs, and translations commuting with the group keep the degree.

## Main definitions

* `TorusTheorem.Incidence.delta`: the difference of a chain and its translate.
* `TorusTheorem.Incidence.aug`: the total of the coefficients of a chain of vertices.
* `TorusTheorem.Incidence.HasDegree`: the degree of a cycle modulo such a subgroup.
-/

open Finsupp

namespace TorusTheorem

variable {G W : Type} [Group G] [MulAction G W]

/-- The first axis of a frame has infinite order. -/
theorem Frame.eq_zero_of_a_zpow {A : Subgroup G} (B : Frame A) {n : ℤ} (h : B.a ^ n = 1) : n = 0 :=
  (B.unique n 0 (by simp [h])).1

namespace Incidence

variable (C : Incidence G W)

/-- The difference of a chain and its translate. -/
noncomputable def delta {k : ℕ} (g : G) : (C.Cell k →₀ ℚ) →ₗ[ℚ] C.Cell k →₀ ℚ :=
  LinearMap.id - push (g • ·)

/-- The total of the coefficients of a chain of vertices. -/
noncomputable def aug : (C.Cell 0 →₀ ℚ) →ₗ[ℚ] ℚ :=
  linearCombination ℚ fun _ => (1 : ℚ)

/-- The cycle `z` of orbits of a framed subgroup has degree `e`. -/
def HasDegree {A : Subgroup G} (B : Frame A) (z : C.Orb A 2 →₀ ℚ) (e : ℚ) : Prop :=
  ∃ (z₀ : C.Cell 2 →₀ ℚ) (y w : C.Cell 1 →₀ ℚ) (x : C.Cell 0 →₀ ℚ),
    push (C.cls A) z₀ = z ∧ C.d 1 z₀ = C.delta B.b y + C.delta B.a w ∧ C.d 0 y = C.delta B.a x ∧
      C.aug x = e

variable {C}

/-- Translations by elements that commute commute. -/
theorem push_smul_comm {k : ℕ} {g h : G} (hgh : g * h = h * g) (f : C.Cell k →₀ ℚ) :
    push (g • ·) (push (h • ·) f) = push (h • ·) (push (g • ·) f) := by
  simp only [Finsupp.lmapDomain_apply, ← mapDomain_comp]
  exact congrArg (mapDomain · f) (funext fun x => by simp [smul_smul, hgh])

/-- Differences of commuting elements commute. -/
theorem delta_comm {k : ℕ} {g h : G} (hgh : g * h = h * g) (f : C.Cell k →₀ ℚ) :
    C.delta g (C.delta h f) = C.delta h (C.delta g f) := by
  simp only [delta, LinearMap.sub_apply, LinearMap.id_apply, map_sub, push_smul_comm hgh]
  abel

/-- The boundary commutes with differences. -/
theorem d_delta (k : ℕ) (g : G) (f : C.Cell (k + 1) →₀ ℚ) :
    C.d k (C.delta g f) = C.delta g (C.d k f) := by
  simp only [delta, LinearMap.sub_apply, LinearMap.id_apply, map_sub, d_smul]

/-- Translations commute with differences of commuting elements. -/
theorem push_delta {k : ℕ} {g h : G} (hgh : g * h = h * g) (f : C.Cell k →₀ ℚ) :
    push (g • ·) (C.delta h f) = C.delta h (push (g • ·) f) := by
  simp only [delta, LinearMap.sub_apply, LinearMap.id_apply, map_sub, push_smul_comm hgh]

/-- A difference by an element of the subgroup vanishes on the orbits. -/
theorem push_cls_delta {H : Subgroup G} {k : ℕ} {g : G} (hg : g ∈ H) (f : C.Cell k →₀ ℚ) :
    push (C.cls H) (C.delta g f) = 0 := by
  simp only [delta, LinearMap.sub_apply, LinearMap.id_apply, map_sub, push_cls_push_smul hg,
    sub_self]

/-- Translations keep the total. -/
theorem aug_push_smul (g : G) (f : C.Cell 0 →₀ ℚ) : C.aug (push (g • ·) f) = C.aug f := by
  simp [aug, linearCombination_mapDomain, Function.comp_def]

variable {a b : G}

/-- A chain killed modulo the powers of an element is a difference. -/
theorem exists_delta_eq {k : ℕ} {f : C.Cell k →₀ ℚ}
    (hf : push (C.cls (Subgroup.zpowers a)) f = 0) : ∃ g, C.delta a g = f :=
  exists_sub_eq_of_mapDomain_eq_zero (σ := MulAction.toPerm a)
    (fun x y hxy => by
      obtain ⟨h, hh, rfl⟩ := cls_eq_iff.1 hxy
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hh
      exact ⟨n, by rw [← MulAction.toPermHom_apply, ← map_zpow]; rfl⟩) hf

/-- No chain is its translate by an element of infinite order. -/
theorem eq_zero_of_delta_eq_zero (ha : ∀ n : ℤ, a ^ n = 1 → n = 0) {k : ℕ} {f : C.Cell k →₀ ℚ}
    (hf : C.delta a f = 0) : f = 0 :=
  eq_zero_of_sub_eq_zero (σ := MulAction.toPerm a)
    (fun x n hn => ha n (C.free k _ x (by
      rw [← MulAction.toPermHom_apply, ← map_zpow] at hn
      exact hn))) hf

/-- A chain killed modulo a free abelian group of rank two is a sum of two differences. -/
theorem exists_delta_add_delta_eq {A : Subgroup G} (B : Frame A) {k : ℕ}
    {f : C.Cell k →₀ ℚ} (hf : push (C.cls A) f = 0) :
    ∃ g g', C.delta B.b g + C.delta B.a g' = f := by
  classical
  let R : Submodule ℚ (C.Cell k →₀ ℚ) :=
    LinearMap.range (C.delta B.b) ⊔ LinearMap.range (C.delta B.a)
  have hpow : ∀ (c : G) (n : ℤ) (x : C.Cell k) (r : ℚ),
      single x r - single (c ^ n • x) r ∈ LinearMap.range (C.delta c) := fun c n x r => by
    obtain ⟨g, hg⟩ := exists_delta_eq (C := C) (a := c) (f := single x r - single (c ^ n • x) r) (by
      simp [mapDomain_sub, cls_smul (C := C) (Subgroup.zpow_mem_zpowers c n)])
    exact ⟨g, hg⟩
  let L : (C.Cell k →₀ ℚ) →ₗ[ℚ] C.Cell k →₀ ℚ :=
    LinearMap.id - (push Quotient.out).comp (push (C.cls A))
  have hL : ∀ g, L g ∈ R := fun g => by
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g g' hg hg' => rw [map_add]; exact Submodule.add_mem _ hg hg'
    | single x r =>
      obtain ⟨hh, hx⟩ := shift_spec (H := A) x
      obtain ⟨m, n, hmn⟩ := B.exists_eq _ (A.inv_mem hh)
      have hout : Quotient.out (C.cls A x) = B.a ^ m • B.b ^ n • x := by
        rw [smul_smul, ← hmn, eq_inv_smul_iff, hx]
      have h := Submodule.add_mem R (Submodule.mem_sup_left (hpow B.b n x r))
        (Submodule.mem_sup_right (hpow B.a m (B.b ^ n • x) r))
      rw [sub_add_sub_cancel, ← hout] at h
      simpa [L] using h
  have h := hL f
  simp only [L, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, hf, map_zero,
    sub_zero] at h
  obtain ⟨_, ⟨g, rfl⟩, _, ⟨g', rfl⟩, e⟩ := Submodule.mem_sup.1 h
  exact ⟨g, g', e⟩

/-- Two differences by a basis cancel only through a common chain. -/
theorem exists_eq_delta_of_add_eq_zero {A : Subgroup G} (B : Frame A) {k : ℕ}
    {g g' : C.Cell k →₀ ℚ} (h : C.delta B.b g + C.delta B.a g' = 0) : ∃ u, C.delta B.a u = g := by
  refine exists_delta_eq ?_
  set K := Subgroup.zpowers B.a
  have hbK : ∀ k' ∈ K, B.b * k' = k' * B.b := by
    rintro _ ⟨n, rfl⟩
    exact (B.comm.symm.zpow_right n).eq
  let σ : Equiv.Perm (C.Orb K k) := Quotient.congr (MulAction.toPerm B.b) fun x y => by
    rw [← Quotient.eq, ← Quotient.eq]
    show C.cls K x = C.cls K y ↔ C.cls K (B.b • x) = C.cls K (B.b • y)
    rw [cls_eq_iff, cls_eq_iff]
    refine exists_congr fun h => and_congr_right fun hh => ?_
    rw [smul_smul, ← hbK h hh, mul_smul, smul_left_cancel_iff]
  have hσ : ∀ x, σ (C.cls K x) = C.cls K (B.b • x) := fun x => rfl
  have hpow : ∀ (n : ℤ) (x : C.Cell k), (σ ^ n) (C.cls K x) = C.cls K (B.b ^ n • x) := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      intro x
      rw [zpow_add_one, Equiv.Perm.mul_apply, hσ, ih, smul_smul, ← zpow_add_one]
    | pred n ih =>
      intro x
      have hinv : σ⁻¹ (C.cls K x) = C.cls K (B.b⁻¹ • x) :=
        σ.injective (by rw [hσ, smul_inv_smul]; exact σ.apply_symm_apply _)
      rw [zpow_sub_one, Equiv.Perm.mul_apply, hinv, ih, smul_smul, ← zpow_sub_one]
  refine eq_zero_of_sub_eq_zero (σ := σ) (fun o n hn => ?_) ?_
  · obtain ⟨x, rfl⟩ := cls_surjective o
    rw [hpow, cls_eq_iff] at hn
    obtain ⟨_, ⟨m, rfl⟩, hx⟩ := hn
    rw [smul_smul] at hx
    exact (B.unique m n (C.free k _ x hx)).2
  · have := congrArg (push (C.cls K)) h
    rw [map_add, map_zero, push_cls_delta (Subgroup.mem_zpowers B.a), add_zero] at this
    simp only [delta, LinearMap.sub_apply, LinearMap.id_apply, map_sub] at this
    rw [← this]
    simp only [Finsupp.lmapDomain_apply, ← mapDomain_comp]
    rfl

/-- The boundary of finite chains agrees with that of all chains. -/
theorem dhat_coe (k : ℕ) (f : C.Cell (k + 1) →₀ ℚ) : C.dhat k f = C.d k f := by
  classical
  funext y
  simp only [dhat, d, linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr_of_eq_on_inter ?_ ?_ fun _ _ _ => rfl
  · intro x _ hx
    rw [Finsupp.notMem_support_iff.1 hx, zero_mul]
  · intro x _ hx
    rw [C.mem_coface, not_not] at hx
    rw [hx, mul_zero]

section Good

variable (hC : C.IsGood)

include hC

/-- **A finite cycle of triangles bounds.** -/
theorem exact_two {z : C.Cell 2 →₀ ℚ} (hz : C.d 1 z = 0) : ∃ u, C.d 2 u = z := by
  obtain ⟨n, P, hnP⟩ := hC.exists_potential z (by rw [dhat_coe, hz, Finsupp.coe_zero])
  obtain ⟨w₀⟩ := hC.nonempty_plane
  have hinj : Function.Injective (C.cls (⊥ : Subgroup G) (k := 2)) := fun x y e => by
    obtain ⟨h, hh, rfl⟩ := cls_eq_iff.1 e
    rw [Subgroup.mem_bot.1 hh, one_smul]
  have hcut : IsCut (⊥ : Subgroup G) {w | P w ∈ ({P w₀} : Set ℚ)} :=
    isCut_level hC z.support
      (fun t ht => ⟨1, one_mem _, t, Finsupp.mem_support_iff.2 (hnP ▸ ht), one_smul _ t⟩)
      (fun h hh w => by rw [Subgroup.mem_bot.1 hh, one_smul]) _
  have hP : ∀ w, P w = P w₀ := fun w => by
    rcases hC.trivial_cut _ hcut with e | e
    · exact (Set.eq_empty_iff_forall_notMem.1 e w₀ rfl).elim
    · exact Set.eq_univ_iff_forall.1 e w
  obtain ⟨u, hu⟩ := exists_dorb_eq_jump hC (c := push (C.cls ⊥) z)
    (by rw [hnP]; exact funext fun x => mapDomain_apply hinj z x) hP
    (fun h hh q => by rw [Subgroup.mem_bot.1 hh, one_smul])
  obtain ⟨f, rfl⟩ := push_cls_surjective u
  rw [← push_d] at hu
  exact ⟨f, mapDomain_injective hinj hu⟩

/-- **A cycle modulo an infinite cyclic group bounds.** -/
theorem exists_dorb_eq_of_zpowers (ha : ∀ n : ℤ, a ^ n = 1 → n = 0)
    {z : C.Orb (Subgroup.zpowers a) 2 →₀ ℚ} (hz : C.dorb (Subgroup.zpowers a) 1 z = 0) :
    ∃ v, C.dorb (Subgroup.zpowers a) 2 v = z := by
  obtain ⟨z₀, rfl⟩ := push_cls_surjective z
  rw [← push_d] at hz
  obtain ⟨w, hw⟩ := exists_delta_eq hz
  obtain ⟨v, hv⟩ := hC.exact_one w (eq_zero_of_delta_eq_zero ha (by rw [← d_delta, hw, d_d]))
  obtain ⟨T, hT⟩ := exact_two hC (z := z₀ - C.delta a v)
    (by rw [map_sub, d_delta, hv, hw, sub_self])
  refine ⟨push (C.cls _) T, ?_⟩
  rw [← push_d, hT, map_sub, push_cls_delta (Subgroup.mem_zpowers a), sub_zero]

variable {A : Subgroup G} (B : Frame A)


omit hC in
/-- A cycle has a degree. -/
theorem exists_hasDegree {z : C.Orb A 2 →₀ ℚ} (hz : C.dorb A 1 z = 0) :
    ∃ e, C.HasDegree B z e := by
  obtain ⟨z₀, rfl⟩ := push_cls_surjective z
  rw [← push_d] at hz
  obtain ⟨y, w, hyw⟩ := exists_delta_add_delta_eq B hz
  obtain ⟨x, hx⟩ := exists_eq_delta_of_add_eq_zero B (g := C.d 0 y) (g' := C.d 0 w)
    (by rw [← d_delta, ← d_delta, ← map_add, hyw, d_d])
  exact ⟨_, z₀, y, w, x, rfl, hyw.symm, hx.symm, rfl⟩

/-- **A cycle of degree zero bounds.** -/
theorem exists_dorb_eq_of_hasDegree {z : C.Orb A 2 →₀ ℚ} (h : C.HasDegree B z 0) :
    ∃ v, C.dorb A 2 v = z := by
  obtain ⟨z₀, y, w, x, rfl, hz, hy, hx⟩ := h
  obtain ⟨u, rfl⟩ := hC.exact_zero x hx
  obtain ⟨v, hv⟩ := hC.exact_one (y - C.delta B.a u) (by rw [map_sub, hy, d_delta, sub_self])
  have hd : C.d 1 (z₀ - C.delta B.b v) = C.delta B.a (w + C.delta B.b u) := by
    rw [map_sub, d_delta, hz, hv, map_sub, map_add, delta_comm B.comm]
    abel
  obtain ⟨v', hv'⟩ := hC.exact_one (w + C.delta B.b u)
    (eq_zero_of_delta_eq_zero (fun _ => B.eq_zero_of_a_zpow) (by rw [← d_delta, ← hd, d_d]))
  obtain ⟨T, hT⟩ := exact_two hC (z := z₀ - C.delta B.b v - C.delta B.a v')
    (by rw [map_sub, d_delta, hd, hv', sub_self])
  refine ⟨push (C.cls A) T, ?_⟩
  rw [← push_d, hT, map_sub, map_sub, push_cls_delta B.a_mem, push_cls_delta B.b_mem,
    sub_zero, sub_zero]

/-- **There is a cycle of degree one.** -/
theorem exists_hasDegree_one : ∃ z, C.dorb A 1 z = 0 ∧ C.HasDegree B z 1 := by
  obtain ⟨v₀⟩ := hC.nonempty_cell
  set x : C.Cell 0 →₀ ℚ := single v₀ 1
  have haug : ∀ g : G, C.aug (C.delta g x) = 0 := fun g => by
    rw [delta, LinearMap.sub_apply, LinearMap.id_apply, map_sub, aug_push_smul, sub_self]
  obtain ⟨ea, hea⟩ := hC.exact_zero _ (haug B.a)
  obtain ⟨eb, heb⟩ := hC.exact_zero _ (haug B.b)
  obtain ⟨s, hs⟩ := hC.exact_one (C.delta B.b ea + C.delta B.a (-eb))
    (by rw [map_add, d_delta, d_delta, map_neg, hea, heb, map_neg, delta_comm B.comm,
      add_neg_cancel])
  refine ⟨push (C.cls A) s, ?_, s, ea, -eb, x, rfl, hs, hea, by simp [x, aug]⟩
  rw [← push_d, hs, map_add, push_cls_delta B.a_mem, push_cls_delta B.b_mem, add_zero]

omit hC in
/-- A linear combination has the combination of the degrees. -/
theorem HasDegree.linear {z z' : C.Orb A 2 →₀ ℚ} {e e' : ℚ} (h : C.HasDegree B z e)
    (h' : C.HasDegree B z' e') (r r' : ℚ) :
    C.HasDegree B (r • z + r' • z') (r * e + r' * e') := by
  obtain ⟨z₀, y, w, x, hz₀, hz, hy, hx⟩ := h
  obtain ⟨z₀', y', w', x', hz₀', hz', hy', hx'⟩ := h'
  refine ⟨r • z₀ + r' • z₀', r • y + r' • y', r • w + r' • w', r • x + r' • x', ?_, ?_, ?_, ?_⟩
  · simp only [map_add, map_smul, hz₀, hz₀']
  · simp only [map_add, map_smul, hz, hz', smul_add]
    abel
  · simp only [map_add, map_smul, hy, hy']
  · simp only [map_add, map_smul, hx, hx', smul_eq_mul]

omit hC in
/-- **A boundary has no degree but zero.** -/
theorem HasDegree.eq_zero_of_dorb_eq {v : C.Orb A 3 →₀ ℚ} {e : ℚ}
    (h : C.HasDegree B (C.dorb A 2 v) e) : e = 0 := by
  obtain ⟨z₀, y, w, x, hz₀, hz, hy, hx⟩ := h
  obtain ⟨v₀, rfl⟩ := push_cls_surjective v
  obtain ⟨g, g', hg⟩ := exists_delta_add_delta_eq B (f := z₀ - C.d 2 v₀)
    (by rw [map_sub, hz₀, push_d, sub_self])
  have hd : C.delta B.b (y - C.d 1 g) + C.delta B.a (w - C.d 1 g') = 0 := by
    have := congrArg (C.d 1) hg
    rw [map_sub, d_d, sub_zero, hz, map_add, d_delta, d_delta] at this
    rw [map_sub, map_sub, sub_add_sub_comm, ← this, sub_self]
  obtain ⟨u, hu⟩ := exists_eq_delta_of_add_eq_zero B hd
  have hux : x - C.d 0 u = 0 := by
    refine eq_zero_of_delta_eq_zero (fun _ => B.eq_zero_of_a_zpow) ?_
    have := congrArg (C.d 0) hu
    rw [d_delta, map_sub, d_d, sub_zero, hy] at this
    rw [map_sub, this, sub_self]
  rw [← hx, sub_eq_zero.1 hux]
  exact aug_d u

omit hC in
/-- A translation commuting with the group keeps the degree. -/
theorem HasDegree.smul {c : G} (hc : ∀ h ∈ A, c * h = h * c) {z₀ : C.Cell 2 →₀ ℚ} {e : ℚ}
    (h : C.HasDegree B (push (C.cls A) z₀) e) :
    C.HasDegree B (push (C.cls A) (push (c • ·) z₀)) e := by
  obtain ⟨z₁, y, w, x, hz₁, hz, hy, hx⟩ := h
  refine ⟨push (c • ·) z₁, push (c • ·) y, push (c • ·) w, push (c • ·) x, ?_, ?_, ?_, ?_⟩
  · obtain ⟨g, g', hg⟩ := exists_delta_add_delta_eq B (f := z₁ - z₀)
      (by rw [map_sub, hz₁, sub_self])
    rw [← sub_eq_zero, ← map_sub, ← map_sub, ← hg, map_add, map_add,
      push_delta (hc B.a B.a_mem), push_delta (hc B.b B.b_mem),
      push_cls_delta B.a_mem, push_cls_delta B.b_mem, add_zero]
  · rw [d_smul, hz, map_add, push_delta (hc B.a B.a_mem), push_delta (hc B.b B.b_mem)]
  · rw [d_smul, hy, push_delta (hc B.a B.a_mem)]
  · rw [aug_push_smul, hx]

end Good

end Incidence

end TorusTheorem
