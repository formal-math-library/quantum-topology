import Canon.Lemmas.Topology.RealInfinityStages
import Canon.Geometry.Manifold.Instances.Grassmannian

noncomputable section

open Set

namespace StableBOColimit

/-- The shift `ℝ^∞ → ℝ^∞`, `(x₀, x₁, …) ↦ (0, x₀, x₁, …)`. -/
def shift : RealInfinity →ₗ[ℝ] RealInfinity :=
  Finsupp.lmapDomain ℝ ℝ Nat.succ

/-- The shift vanishes in coordinate `0`. -/
theorem shift_apply_zero (x : RealInfinity) : shift x 0 = 0 :=
  Finsupp.mapDomain_of_notMem_range (f := Nat.succ) (x : ℕ →₀ ℝ) 0 fun ⟨_, h⟩ => by
    exact Nat.succ_ne_zero _ h

/-- The shift moves coordinate `j` to `j + 1`. -/
theorem shift_apply_succ (x : RealInfinity) (j : ℕ) : shift x (j + 1) = x j :=
  Finsupp.mapDomain_apply (f := Nat.succ) Nat.succ_injective (x : ℕ →₀ ℝ) j

/-- The shift maps the stage `ℝᵏ` into `ℝᵏ⁺¹`. -/
theorem shift_mem_stage {k : ℕ} (x : RealInfinity) (hx : x ∈ RealInfinity.stage k) :
    shift x ∈ RealInfinity.stage (k + 1) := by
  intro i hi
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [shift_apply_succ]
  exact hx j (by omega)

/-- The shift is continuous for the direct limit topology of `ℝ^∞`. -/
theorem continuous_shift : Continuous shift := by
  show @Continuous _ _ (inferInstance : TopologicalSpace RealInfinity) _ _
  rw [continuous_iff_coinduced_le]
  conv_lhs => rw [RealInfinity.topologicalSpace_eq]
  rw [← continuous_iff_coinduced_le]
  refine continuous_iSup_dom.2 fun k => continuous_coinduced_dom.2 ?_
  let g : RealInfinity.stage k → RealInfinity.stage (k + 1) :=
    fun x => ⟨shift x, shift_mem_stage x x.2⟩
  have hg : @Continuous _ _ (RealInfinity.stageTopology k)
      (RealInfinity.stageTopology (k + 1)) g := by
    let F : (ℕ → ℝ) → ℕ → ℝ := fun f i => Nat.casesOn (motive := fun _ => ℝ) i 0 f
    have hF : Continuous F := continuous_pi fun i => by
      rcases i with _ | j
      · exact continuous_const
      · exact continuous_apply j
    have e : (fun x : RealInfinity.stage k => ⇑(g x : RealInfinity)) =
        F ∘ fun x : RealInfinity.stage k => ⇑(x : RealInfinity) := by
      refine funext fun x => funext fun i => ?_
      rcases i with _ | j
      · exact shift_apply_zero x
      · exact shift_apply_succ x j
    unfold RealInfinity.stageTopology
    refine continuous_induced_rng.2 ?_
    rw [Function.comp_def, e]
    exact @Continuous.comp _ _ _ (TopologicalSpace.induced _ _) _ _ _ _ hF continuous_induced_dom
  have hι : @Continuous _ _ (RealInfinity.stageTopology (k + 1)) _
      ((↑) : RealInfinity.stage (k + 1) → RealInfinity) :=
    RealInfinity.continuous_stage_val (k + 1)
  exact @Continuous.comp _ _ _ (RealInfinity.stageTopology k) (RealInfinity.stageTopology (k + 1))
    _ _ _ hι hg

/-- `e₀ ∈ ℝ^∞`. -/
abbrev e₀ : RealInfinity := Finsupp.single 0 1

/-- The subspace `ℝe₀ ⊕ shift W`. -/
def stabSubspace (W : Submodule ℝ RealInfinity) : Submodule ℝ RealInfinity :=
  Submodule.span ℝ {e₀} ⊔ W.map shift

/-- `e₀` is not in the image of the shift. -/
theorem e₀_not_mem_range_shift : e₀ ∉ LinearMap.range shift := by
  rintro ⟨x, hx⟩
  have := DFunLike.congr_fun hx 0
  rw [shift_apply_zero] at this
  exact zero_ne_one (this.trans (Finsupp.single_eq_same (a := 0) (b := (1 : ℝ))))

/-- The frame `(e₀, shift v₀, …, shift v_{n-1})` of the stabilised plane. -/
def stabFrame {n : ℕ} (v : StiefelManifold ℝ RealInfinity n) :
    StiefelManifold ℝ RealInfinity (n + 1) :=
  ⟨Fin.cons e₀ (shift ∘ v.1), by
    refine linearIndependent_finCons.2 ⟨v.2.map' _ (LinearMap.ker_eq_bot.2
      (Finsupp.mapDomain_injective Nat.succ_injective)), fun h => e₀_not_mem_range_shift ?_⟩
    refine (Submodule.span_le.2 ?_) h
    rintro _ ⟨i, rfl⟩
    exact ⟨v.1 i, rfl⟩⟩

/-- The span of the stabilised frame is `ℝe₀ ⊕ shift (span v)`. -/
theorem span_stabFrame {n : ℕ} (v : StiefelManifold ℝ RealInfinity n) :
    (StiefelManifold.span (stabFrame v)).1 = stabSubspace (StiefelManifold.span v).1 := by
  simp only [StiefelManifold.span, stabFrame, stabSubspace, Fin.range_cons, Set.range_comp,
    Submodule.span_insert, Submodule.map_span]

/-- Every `n`-plane of `ℝ^∞` is spanned by an `n`-frame. -/
theorem exists_frame {n : ℕ} (X : Grassmannian ℝ RealInfinity n) :
    ∃ v : StiefelManifold ℝ RealInfinity n, StiefelManifold.span v = X := by
  have : Module.Finite ℝ X.1 := Module.finite_of_rank_eq_nat X.2
  let b := Module.finBasisOfFinrankEq ℝ X.1 (Module.finrank_eq_of_rank_eq X.2)
  refine ⟨⟨X.1.subtype ∘ b, b.linearIndependent.map' _ X.1.ker_subtype⟩, Subtype.ext ?_⟩
  simp only [StiefelManifold.span, Set.range_comp, ← Submodule.map_span, b.span_eq,
    Submodule.map_top, Submodule.range_subtype]

/-- The stabilisation `BO(n) → BO(n + 1)`, `X ↦ ℝe₀ ⊕ shift X`, as a map of sets. -/
def stabFun (n : ℕ) (X : Grassmannian ℝ RealInfinity n) : Grassmannian ℝ RealInfinity (n + 1) :=
  ⟨stabSubspace X.1, by
    obtain ⟨v, rfl⟩ := exists_frame X
    rw [← span_stabFrame]
    exact (StiefelManifold.span (stabFrame v)).2⟩

/-- On frames the stabilisation is `v ↦ (e₀, shift v)`. -/
theorem stabFun_span {n : ℕ} (v : StiefelManifold ℝ RealInfinity n) :
    stabFun n (StiefelManifold.span v) = StiefelManifold.span (stabFrame v) :=
  Subtype.ext (span_stabFrame v).symm

/-- The frame map `v ↦ (e₀, shift v)` is continuous. -/
theorem continuous_stabFrame (n : ℕ) : Continuous (stabFrame (n := n)) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]
    exact continuous_const
  · simp only [Fin.cons_succ, Function.comp_apply]
    exact continuous_shift.comp ((continuous_apply j).comp continuous_subtype_val)

/-- The stabilisation is continuous. -/
theorem continuous_stabFun (n : ℕ) : Continuous (stabFun n) := by
  refine continuous_coinduced_dom.2 ?_
  have : stabFun n ∘ StiefelManifold.span = StiefelManifold.span ∘ stabFrame :=
    funext stabFun_span
  rw [this]
  exact continuous_coinduced_rng.comp (continuous_stabFrame n)

/-- `π_n : ℝ^(ℤ) → ℝ^∞`, `(π_n w)ᵢ = w_{i - n}`. -/
def proj (n : ℕ) : (ℤ →₀ ℝ) →ₗ[ℝ] RealInfinity :=
  Finsupp.lcomapDomain (fun i : ℕ => (i : ℤ) - n) fun i j h => by simpa using h

/-- The coordinates of `π_n w`: `(π_n w)ᵢ = w_{i - n}`. -/
theorem proj_apply (n : ℕ) (w : ℤ →₀ ℝ) (i : ℕ) : proj n w i = w ((i : ℤ) - n) := rfl

/-- `π_n` is surjective. -/
theorem proj_surjective (n : ℕ) : Function.Surjective (proj n) :=
  fun x => ⟨Finsupp.mapDomain (fun i : ℕ => (i : ℤ) - n) (x : ℕ →₀ ℝ),
    Finsupp.leftInverse_lcomapDomain_mapDomain _ _ x⟩

/-- `π_{n+1} w = w_{-n-1} e₀ + shift (π_n w)`. -/
theorem proj_succ (n : ℕ) (w : ℤ →₀ ℝ) :
    proj (n + 1) w = w (-((n : ℤ) + 1)) • e₀ + shift (proj n w) := by
  refine Finsupp.ext fun i => ?_
  rcases i with _ | j
  · change proj (n + 1) w 0 = w (-((n : ℤ) + 1)) * (Finsupp.single 0 1 : ℕ →₀ ℝ) 0 +
      shift (proj n w) 0
    rw [proj_apply, shift_apply_zero, Finsupp.single_eq_same]
    push_cast
    ring_nf
  · change proj (n + 1) w (j + 1) = w (-((n : ℤ) + 1)) * (Finsupp.single 0 1 : ℕ →₀ ℝ) (j + 1) +
      shift (proj n w) (j + 1)
    rw [proj_apply, shift_apply_succ, proj_apply, Finsupp.single_eq_of_ne (by omega)]
    push_cast
    ring_nf

/-- `c e₀ + shift y ∈ ℝe₀ ⊕ shift X` iff `y ∈ X`. -/
theorem add_shift_mem_stabSubspace (W : Submodule ℝ RealInfinity) (c : ℝ) (y : RealInfinity) :
    c • e₀ + shift y ∈ stabSubspace W ↔ y ∈ W := by
  refine ⟨fun h => ?_, fun h => add_mem (Submodule.mem_sup_left (Submodule.smul_mem _ _
    (Submodule.mem_span_singleton_self _))) (Submodule.mem_sup_right ⟨y, h, rfl⟩)⟩
  obtain ⟨a, ha, b, ⟨x, hx, rfl⟩, hab⟩ := Submodule.mem_sup.1 h
  obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 ha
  have : x = y := by
    refine Finsupp.ext fun j => ?_
    have := DFunLike.congr_fun hab (j + 1)
    change d * (Finsupp.single 0 1 : ℕ →₀ ℝ) (j + 1) + shift x (j + 1) =
      c * (Finsupp.single 0 1 : ℕ →₀ ℝ) (j + 1) + shift y (j + 1) at this
    rw [shift_apply_succ, shift_apply_succ, Finsupp.single_eq_of_ne (by omega)] at this
    simp only [mul_zero, zero_add] at this
    exact this
  exact this ▸ hx

/-- The point `ι_n X = π_n⁻¹(X)` of `BO`. -/
def point (n : ℕ) (X : Grassmannian ℝ RealInfinity n) : Submodule ℝ (ℤ →₀ ℝ) :=
  X.1.comap (proj n)

/-- `ι_{n+1}(ℝe₀ ⊕ shift X) = ι_n X` on subspaces of `ℝ^(ℤ)`. -/
theorem point_stabFun (n : ℕ) (X : Grassmannian ℝ RealInfinity n) :
    point (n + 1) (stabFun n X) = point n X := by
  ext w
  change proj (n + 1) w ∈ stabSubspace X.1 ↔ proj n w ∈ X.1
  rw [proj_succ, add_shift_mem_stabSubspace]

/-- `X ↦ π_n⁻¹(X)` is injective, as `π_n` is surjective. -/
theorem point_injective (n : ℕ) : Function.Injective (point n) :=
  fun _ _ h => Subtype.ext (Submodule.comap_injective_of_surjective (proj_surjective n) h)

/-- The underlying set of `BO`: the subspaces `π_n⁻¹(X)` of `ℝ^(ℤ)`, `X ∈ BO(n)`, `n ∈ ℕ`. -/
def Carrier : Type :=
  {V : Submodule ℝ (ℤ →₀ ℝ) // ∃ n, ∃ X : Grassmannian ℝ RealInfinity n, point n X = V}

/-- `ι_n : BO(n) → BO` as a map of sets. -/
def inclFun (n : ℕ) (X : Grassmannian ℝ RealInfinity n) : Carrier := ⟨point n X, n, X, rfl⟩

/-- `BO` carries the finest topology making every `ι_n` continuous; an instance inside this
namespace only. -/
scoped instance topology : TopologicalSpace Carrier :=
  ⨆ n, TopologicalSpace.coinduced (inclFun n) inferInstance

/-- The stabilisation is `X ↦ ℝe₀ ⊕ shift X`. -/
theorem stabFun_val (n : ℕ) (X : Grassmannian ℝ RealInfinity n) :
    (stabFun n X).1 = Submodule.span ℝ {(Finsupp.single 0 1 : RealInfinity)} ⊔ X.1.map shift :=
  rfl

/-- Each `ι_n : BO(n) → BO` is continuous. -/
theorem continuous_inclFun (n : ℕ) : Continuous (inclFun n) :=
  continuous_iff_coinduced_le.2 (le_iSup (fun k =>
    TopologicalSpace.coinduced (inclFun k) inferInstance) n)

/-- `ι_{n+1}(ℝe₀ ⊕ shift X) = ι_n X`. -/
theorem inclFun_stabFun (n : ℕ) (X : Grassmannian ℝ RealInfinity n) :
    inclFun (n + 1) (stabFun n X) = inclFun n X :=
  Subtype.ext (point_stabFun n X)

/-- Each `ι_n` is injective. -/
theorem inclFun_injective (n : ℕ) : Function.Injective (inclFun n) :=
  fun _ _ h => point_injective n (congrArg Subtype.val h)

/-- Every point of `BO` is some `ι_n X`. -/
theorem exists_inclFun_eq (y : Carrier) : ∃ n X, inclFun n X = y :=
  match y with
  | ⟨_, n, X, h⟩ => ⟨n, X, Subtype.ext h⟩

/-- A set is open in `BO` iff its preimage under every `ι_n` is open. -/
theorem isOpen_iff (U : Set Carrier) : IsOpen U ↔ ∀ n, IsOpen (inclFun n ⁻¹' U) := by
  change @IsOpen _ (⨆ n, TopologicalSpace.coinduced (inclFun n) inferInstance) U ↔ _
  rw [isOpen_iSup_iff]
  rfl

/-- A set is closed in `BO` iff its preimage under every `ι_n` is closed. -/
theorem isClosed_iff (C : Set Carrier) : IsClosed C ↔ ∀ n, IsClosed (inclFun n ⁻¹' C) := by
  simp only [← isOpen_compl_iff, isOpen_iff, Set.preimage_compl]

/-- The line `ℝv ∈ BO(1)` spanned by a non-zero vector `v`. -/
def line (v : RealInfinity) (hv : v ≠ 0) : Grassmannian ℝ RealInfinity 1 :=
  StiefelManifold.span ⟨fun _ => v, linearIndependent_unique_iff.2 hv⟩

/-- The line `ℝv` is the span of `v`. -/
theorem line_val (v : RealInfinity) (hv : v ≠ 0) : (line v hv).1 = Submodule.span ℝ {v} := by
  simp only [line, StiefelManifold.span, Set.range_const]

/-- The coordinate vector `eᵢ ∈ ℝ^∞`. -/
def unitVec (i : ℕ) : RealInfinity := Finsupp.single i 1

/-- The coordinate vector `eᵢ` is not zero. -/
theorem unitVec_ne_zero (i : ℕ) : unitVec i ≠ 0 :=
  Finsupp.single_ne_zero.2 one_ne_zero

/-- The lines `ℝe₀` and `ℝe₁` are different points of `BO(1) = ℝP^∞`. -/
theorem line_zero_ne_line_one : line _ (unitVec_ne_zero 0) ≠ line _ (unitVec_ne_zero 1) := by
  intro h
  have hm : unitVec 0 ∈ (line _ (unitVec_ne_zero 1)).1 := by
    rw [← h, line_val]
    exact Submodule.mem_span_singleton_self _
  rw [line_val, Submodule.mem_span_singleton] at hm
  obtain ⟨a, ha⟩ := hm
  have := DFunLike.congr_fun ha 0
  change a * (Finsupp.single 1 1 : ℕ →₀ ℝ) 0 = (Finsupp.single 0 1 : ℕ →₀ ℝ) 0 at this
  rw [Finsupp.single_eq_of_ne (by omega), Finsupp.single_eq_same, mul_zero] at this
  exact zero_ne_one this

/-- `ι₁(ℝe₀) ≠ ι₁(ℝe₁)`: `BO` has two different points. -/
theorem inclFun_line_ne :
    inclFun 1 (line _ (unitVec_ne_zero 0)) ≠ inclFun 1 (line _ (unitVec_ne_zero 1)) :=
  fun h => line_zero_ne_line_one (inclFun_injective 1 h)

end StableBOColimit
