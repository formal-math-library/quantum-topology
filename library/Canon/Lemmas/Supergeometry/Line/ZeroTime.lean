import Canon.Lemmas.Supergeometry.Embedding
import Canon.Lemmas.Supergeometry.Line.Domain

/-!
# The points of time zero in open parts of `S × ℝ^{1|1}`

## Main definitions

* `Supermanifold.zeroIncl q h₀`: the inclusion of the part where the time is zero.
* `Supermanifold.afterZero V`, `Supermanifold.beforeZero V`: the parts where it is positive or
  negative.
-/

open TopologicalSpace Set Topology

noncomputable section

universe u

namespace Supermanifold

/-- A morphism with a retraction is an embedding. -/
theorem Hom.isEmbedding_of_comp_eq_id {M N : Supermanifold.{u}} {g : Hom N M} {r : Hom M N}
    (h : r.comp g = .id N) : g.IsEmbedding := by
  have hx : ∀ x, r (g x) = x := fun x => congrArg (fun k : Hom N N => k x) h
  refine ⟨.of_leftInverse hx r.toContinuousMap.continuous g.toContinuousMap.continuous,
    fun V b x hxV => ?_⟩
  have hV : Opens.comap g.toContinuousMap (Opens.comap r.toContinuousMap V) ≤ V := fun y hy =>
    (hx y) ▸ hy
  refine ⟨Opens.comap r.toContinuousMap V, hV, r.pullback V b, ?_, ?_⟩
  · exact (congrArg (· ∈ V) (hx x)).mpr hxV
  · have e := congrArg (fun k : SuperCommAlgebra.Hom _ _ => k b)
      (Hom.pullTo_congr h (V := V) (W := Opens.comap (r.comp g).toContinuousMap V) le_rfl hV)
    exact (N.restrict_refl _ _).symm.trans e

variable {p q : ℕ} {W : Opens (EuclideanSpace ℝ (Fin p))}
  {V : Opens (EuclideanSpace ℝ (Fin (p + 1)))}

/-- The inclusion of the part of `S × ℝ^{1|1}` where the time is zero. -/
def zeroIncl (q : ℕ) (h₀ : ∀ s ∈ W, (initialLast p).symm (s, 0) ∈ V) :
    Hom (superDomain p (q + 1) W) (superDomain (p + 1) (q + 1) V) :=
  toDomain (Fin.snoc (α := fun _ => (superDomain p (q + 1) W).functions ⊤) evenCoordinate 0)
    oddCoordinate (Fin.lastCases (by simp) fun i => by simp [parity_evenCoordinate])
    parity_oddCoordinate fun x => ⟨_, h₀ _ x.1.2, Fin.lastCases (by simp [initialLast])
      fun i => by simpa [initialLast] using evalAt_evenCoordinate x i⟩

theorem zeroIncl_castSucc (h₀ : ∀ s ∈ W, (initialLast p).symm (s, 0) ∈ V) (i : Fin p) :
    (zeroIncl q h₀).onGlobal (evenCoordinate i.castSucc) = evenCoordinate i := by
  rw [zeroIncl, toDomain_evenCoordinate, Fin.snoc_castSucc]

theorem zeroIncl_last (h₀ : ∀ s ∈ W, (initialLast p).symm (s, 0) ∈ V) :
    (zeroIncl q h₀).onGlobal (evenCoordinate (Fin.last p)) = 0 := by
  rw [zeroIncl, toDomain_evenCoordinate, Fin.snoc_last]

theorem zeroIncl_odd (h₀ : ∀ s ∈ W, (initialLast p).symm (s, 0) ∈ V) (j : Fin (q + 1)) :
    (zeroIncl q h₀).onGlobal (oddCoordinate j) = oddCoordinate j :=
  toDomain_oddCoordinate _ _ _ _ _ j

theorem zeroIncl_apply (h₀ : ∀ s ∈ W, (initialLast p).symm (s, 0) ∈ V) (s : W) :
    (zeroIncl q h₀ s).1 = (initialLast p).symm (s.1, 0) := by
  refine WithLp.ofLp_injective 2 (funext fun i => ?_)
  refine (evalAt_onGlobal_evenCoordinate (zeroIncl q h₀) i s).symm.trans ?_
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [zeroIncl_last]
    simp [initialLast]
  · rw [zeroIncl_castSucc]
    refine (evalAt_evenCoordinate (V := ⊤) ⟨s, trivial⟩ i).trans ?_
    simp [initialLast]

theorem isEmbedding_zeroIncl (h : ∀ x ∈ V, initial x ∈ W)
    (h₀ : ∀ s ∈ W, (initialLast p).symm (s, 0) ∈ V) : (zeroIncl q h₀).IsEmbedding :=
  Hom.isEmbedding_of_comp_eq_id (r := toDomain (fun i => evenCoordinate i.castSucc) oddCoordinate
    (fun _ => parity_evenCoordinate _) (fun _ => parity_oddCoordinate _)
    fun x => ⟨initial x.1.1, h _ x.1.2, fun i => evalAt_evenCoordinate x i.castSucc⟩)
    (hom_ext_coordinates (fun i => by
      rw [onGlobal_comp, toDomain_evenCoordinate, zeroIncl_castSucc]
      rfl) fun j => by
      rw [onGlobal_comp, toDomain_oddCoordinate, zeroIncl_odd]
      rfl)

theorem range_zeroIncl (h : ∀ x ∈ V, initial x ∈ W)
    (h₀ : ∀ s ∈ W, (initialLast p).symm (s, 0) ∈ V) :
    range (zeroIncl q h₀) = {x : V | x.1 (Fin.last p) = 0} := by
  refine Subset.antisymm ?_ fun x hx => ⟨⟨initial x.1, h _ x.2⟩, Subtype.ext ?_⟩
  · rintro _ ⟨s, rfl⟩
    exact (congrArg (fun z : EuclideanSpace ℝ (Fin (p + 1)) => z (Fin.last p))
      (zeroIncl_apply h₀ s)).trans (by simp [initialLast])
  · refine (zeroIncl_apply h₀ _).trans ((initialLast p).symm_apply_eq.2 (Prod.ext rfl hx.symm))

theorem continuous_last : Continuous fun x : V => x.1 (Fin.last p) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last p)).continuous.comp continuous_subtype_val

/-- Near a point with time zero there are points with positive and with negative time. -/
theorem mem_closure_of_last_eq_zero {x : V} (hx : x.1 (Fin.last p) = 0) {A : Set ℝ}
    (hA : ∃ᶠ t in 𝓝 0, t ∈ A) : x ∈ closure {y : V | y.1 (Fin.last p) ∈ A} := by
  refine mem_closure_iff.2 fun O hO hxO => ?_
  have hφ : Continuous fun t => (initialLast p).symm (initial x.1, t) :=
    (initialLast p).symm.continuous.comp (by fun_prop)
  have h0 : (initialLast p).symm (initial x.1, 0) = x.1 :=
    (initialLast p).symm_apply_eq.2 (Prod.ext rfl hx.symm)
  obtain ⟨t, ht, y, hy, e⟩ := (hA.and_eventually (((V.2.isOpenMap_subtype_val _ hO).preimage
    hφ).mem_nhds (show _ ∈ _ from ⟨x, hxO, h0.symm⟩))).exists
  refine ⟨y, hy, show y.1 (Fin.last p) ∈ A from e ▸ ?_⟩
  simpa [initialLast] using ht

variable (V) in
/-- The part where the time is positive. -/
def afterZero : Opens V :=
  ⟨{x | 0 < x.1 (Fin.last p)}, isOpen_lt continuous_const continuous_last⟩

variable (V) in
/-- The part where the time is negative. -/
def beforeZero : Opens V :=
  ⟨{x | x.1 (Fin.last p) < 0}, isOpen_lt continuous_last continuous_const⟩

theorem disjoint_afterZero : Disjoint (afterZero V : Set V) (beforeZero V) :=
  disjoint_left.2 fun x (h : 0 < x.1 (Fin.last p)) h' => lt_asymm h h'

variable (h : ∀ x ∈ V, initial x ∈ W) (h₀ : ∀ s ∈ W, (initialLast p).symm (s, 0) ∈ V)

include h in
theorem compl_range_zeroIncl :
    (range (zeroIncl q h₀))ᶜ = (afterZero V : Set V) ∪ beforeZero V :=
  (congrArg compl (range_zeroIncl h h₀)).trans
    (Set.ext fun _ => lt_or_lt_iff_ne.symm.trans or_comm)

include h in
theorem range_zeroIncl_subset_closure :
    range (zeroIncl q h₀) ⊆ closure (afterZero V : Set V) ∩ closure (beforeZero V : Set V) :=
  (range_zeroIncl h h₀).subset.trans fun _ hx =>
    ⟨mem_closure_of_last_eq_zero hx (frequently_gt_nhds 0),
      mem_closure_of_last_eq_zero hx (frequently_lt_nhds 0)⟩

theorem time_zeroIncl : ∀ c ∈ (LineFamily.ofDomain q h).atlas,
    (zeroIncl q h₀).pullback c.domain c.coords.time = 0 := by
  rintro _ rfl
  exact (restrict_onGlobal (zeroIncl q h₀) _).symm.trans
    ((congrArg _ (zeroIncl_last h₀)).trans (map_zero _))

theorem proj_zeroIncl (s : W) : (LineFamily.ofDomain q h).proj (zeroIncl q h₀ s) = s :=
  Subtype.ext ((domainProj_apply h _).trans ((congrArg initial (zeroIncl_apply h₀ s)).trans
    (congrArg Prod.fst ((initialLast p).apply_symm_apply (s.1, 0)))))

theorem isProperMap_zeroIncl :
    IsProperMap ((LineFamily.ofDomain q h).proj.comp (zeroIncl q h₀)) :=
  (congrArg IsProperMap (funext fun s => (proj_zeroIncl h h₀ s).symm)).mp isProperMap_id

end Supermanifold

end
