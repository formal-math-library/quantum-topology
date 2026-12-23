/-
The Hopf trace count of a map of a fat graph and of the closed surface of its boundary cycles.
-/
import Canon.Lemmas.LinearAlgebra.TracePowersTwo
import Canon.Lemmas.Lie.TraceRigidity
import Canon.Lemmas.Surface.FatGraph.Composition
import Canon.Lemmas.Surface.FatGraph.EulerCount
import Canon.Lemmas.Surface.FatGraph.Gluing.Data
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.PID
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Fixed vertices and crossings of a map of a fat graph

For a map of a connected fat graph to itself the fixed vertices less the signed crossings, the
occurrences of an edge in its own image, are one less the trace on the cycles of the graph.  When
the map carries the boundary cycles into boundary cycles by a permutation, the trace on the
cycles of the surface with these boundary cycles filled follows.  So if that surface has rank at
least three and the map is injective on it, some iterate has a count other than minus the number
of fixed boundary cycles.

* `Surface.FatGraph.WalkMap.chainMap`, `Surface.FatGraph.WalkMap.hopfCount`: the map of chains and
  the count.
* `Surface.FatGraph.cycles`, `Surface.FatGraph.faceChain`: the cycles and the boundary cycles.
* `Surface.FatGraph.two_mul_finrank_closedCycles`: the rank.
* `Surface.FatGraph.FatMap.exists_hopfCount_ne`: an iterate with another count.
-/

noncomputable section

open Classical Finset Module

namespace Surface

namespace FatGraph

variable {G H K : FatGraph}

/-- The vertices form a finite type. -/
instance instFintypeVertex (G : FatGraph) : Fintype G.Vertex :=
  Fintype.ofFinite _

/-- The boundary cycles. -/
abbrev Face (G : FatGraph) : Type :=
  Quotient (Equiv.Perm.SameCycle.setoid G.nextPerm)

/-- The boundary cycles form a finite type. -/
instance instFintypeFace (G : FatGraph) : Fintype G.Face :=
  Fintype.ofFinite _

/-- The boundary cycle of a dart. -/
def face (G : FatGraph) (d : G.Dart) : G.Face :=
  Quotient.mk _ d

/-- The boundary cycle of the next dart at a vertex is that of the reversed dart. -/
theorem face_σ (d : G.Dart) : G.face (G.σ d) = G.face (G.τ d) :=
  (Quotient.sound <| show G.nextPerm.SameCycle (G.τ d) (G.σ d) from
    ⟨1, by
      simp only [zpow_one, nextPerm, Equiv.trans_apply]
      exact congrArg G.σ (G.τ_τ d)⟩).symm

/-! ### Chains -/

/-- How often a list of darts runs along each dart, less how often against it. -/
def flow (l : List G.Dart) (e : G.Dart) : ℚ :=
  (l.count e : ℚ) - l.count (G.τ e)

@[simp]
theorem flow_nil : flow ([] : List G.Dart) = 0 := by
  ext e
  simp [flow]

theorem flow_append (l m : List G.Dart) : flow (l ++ m) = flow l + flow m := by
  ext e
  simp [flow]
  ring

theorem flow_cons (a : G.Dart) (l : List G.Dart) : flow (a :: l) = flow [a] + flow l :=
  flow_append [a] l

theorem flow_revWalk (l : List G.Dart) : flow (G.revWalk l) = -flow l := by
  have hτ : Function.Injective G.τ := (Function.Involutive.injective G.τ_τ)
  ext e
  have h : ∀ x, (G.revWalk l).count x = l.count (G.τ x) := fun x => by
    conv_lhs => rw [← G.τ_τ x]
    rw [revWalk, List.count_map_of_injective _ _ hτ, List.count_reverse]
  simp [flow, h, G.τ_τ]

theorem flow_singleton (a : G.Dart) :
    flow [a] = Pi.single a (1 : ℚ) - Pi.single (G.τ a) 1 := by
  ext e
  have : a = G.τ e ↔ e = G.τ a := by constructor <;> (intro h; rw [h, G.τ_τ])
  simp [flow, Pi.single_apply, List.count_singleton, eq_comm (a := e) (b := a), this]

/-- The chains: functions which change sign under the reversal. -/
def chains (G : FatGraph) : Submodule ℚ (G.Dart → ℚ) where
  carrier := {f | ∀ d, f (G.τ d) = -f d}
  add_mem' hf hg d := by simp [hf d, hg d]; ring
  zero_mem' := by simp
  smul_mem' c f hf d := by simp [hf d]

theorem flow_mem_chains (l : List G.Dart) : flow l ∈ G.chains := fun d => by
  simp [flow, G.τ_τ]

/-- A chain is the sum of its edges. -/
theorem eq_sum_flow {f : G.Dart → ℚ} (hf : f ∈ G.chains) :
    f = ∑ d, ((1 / 2 : ℚ) * f d) • flow [d] := by
  ext e
  have h : ∀ d, e = G.τ d ↔ d = G.τ e := fun d => by constructor <;> (intro h; rw [h, G.τ_τ])
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, flow_singleton, Pi.sub_apply,
    Pi.single_apply, h, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
  simp [hf e]
  ring

/-- The boundary of a chain. -/
def boundary (G : FatGraph) : (G.Dart → ℚ) →ₗ[ℚ] (G.Vertex → ℚ) where
  toFun f v := -∑ d with G.tail d = v, f d
  map_add' f f' := by ext v; simp [Finset.sum_add_distrib]; ring
  map_smul' c f := by ext v; simp [Finset.mul_sum]

theorem boundary_singleton (a : G.Dart) :
    G.boundary (flow [a]) = Pi.single (G.tail (G.τ a)) 1 - Pi.single (G.tail a) 1 := by
  ext v
  simp [boundary, flow_singleton, Pi.single_apply, Finset.sum_sub_distrib, eq_comm (a := v)]

theorem boundary_flow : ∀ {l : List G.Dart} {u v : G.Dart}, G.IsWalk u l v →
    G.boundary (flow l) = Pi.single (G.tail v) 1 - Pi.single (G.tail u) 1
  | [], u, v, h => by
    rw [flow_nil, map_zero, tail_eq_iff.2 (show G.SameVertex u v from h), sub_self]
  | a :: l, u, v, h => by
    rw [flow_cons, map_add, boundary_singleton, boundary_flow h.2, tail_eq_iff.2 h.1]
    abel

/-- The cycles. -/
def cycles (G : FatGraph) : Submodule ℚ (G.Dart → ℚ) :=
  G.chains ⊓ LinearMap.ker G.boundary

/-- The chain of a combination of boundary cycles. -/
def faceChain (G : FatGraph) : (G.Face → ℚ) →ₗ[ℚ] (G.Dart → ℚ) where
  toFun a e := a (G.face e) - a (G.face (G.τ e))
  map_add' a b := by ext e; simp; ring
  map_smul' c a := by ext e; simp; ring

theorem faceChain_mem (a : G.Face → ℚ) : G.faceChain a ∈ G.cycles := by
  refine ⟨fun d => by simp [faceChain, G.τ_τ], LinearMap.mem_ker.2 (funext fun v => ?_)⟩
  simp only [boundary, faceChain, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_sub_distrib,
    Pi.zero_apply, neg_eq_zero, sub_eq_zero]
  exact (Finset.sum_equiv G.σ (fun d => by simp [tail_σ]) fun d _ => by rw [face_σ]).symm

/-- The cycles of the surface with filled boundary cycles. -/
abbrev ClosedCycles (G : FatGraph) : Type :=
  G.cycles ⧸ (LinearMap.range G.faceChain).comap G.cycles.subtype

/-! ### The map of chains -/

namespace WalkMap

variable (g : WalkMap G H)

/-- The image of a vertex. -/
def vertexImage (v : G.Vertex) : H.Vertex :=
  H.tail (g.base v.out)

theorem vertexImage_tail (d : G.Dart) : g.vertexImage (G.tail d) = H.tail (g.base d) :=
  tail_eq_iff.2 (g.sameVertex_base (Quotient.exact (Quotient.out_eq (G.tail d))))

/-- The map of chains: every edge goes to the flow of its image. -/
def chainMap : (G.Dart → ℚ) →ₗ[ℚ] (H.Dart → ℚ) :=
  Fintype.linearCombination ℚ fun d => (1 / 2 : ℚ) • flow (g.word d)

theorem chainMap_mem (f : G.Dart → ℚ) : g.chainMap f ∈ H.chains := by
  rw [chainMap, Fintype.linearCombination_apply]
  exact Submodule.sum_mem _ fun d _ =>
    Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (flow_mem_chains _))

theorem chainMap_flow : ∀ l : List G.Dart, g.chainMap (flow l) = flow (g.wordImage l)
  | [] => by simp [wordImage]
  | a :: l => by
    have h : g.chainMap (flow [a]) = flow (g.word a) := by
      rw [flow_singleton, map_sub, chainMap, Fintype.linearCombination_apply_single,
        Fintype.linearCombination_apply_single, g.word_τ, flow_revWalk]
      module
    rw [flow_cons, map_add, h, chainMap_flow l, ← flow_append]
    rfl

theorem chainMap_comp_apply (g' : WalkMap H K) (f : G.Dart → ℚ) :
    (g'.comp g).chainMap f = g'.chainMap (g.chainMap f) := by
  simp only [chainMap, Fintype.linearCombination_apply, map_sum, map_smul]
  refine sum_congr rfl fun d _ => congrArg _ (congrArg _ ?_)
  change _ = g'.chainMap (flow (g.word d))
  rw [chainMap_flow]
  rfl

theorem chainMap_id {f : G.Dart → ℚ} (hf : f ∈ G.chains) :
    (WalkMap.id G).chainMap f = f := by
  conv_rhs => rw [eq_sum_flow hf]
  rw [chainMap, Fintype.linearCombination_apply]
  refine sum_congr rfl fun d _ => ?_
  rw [WalkMap.id_word, smul_smul, mul_comm]

theorem boundary_chainMap {f : G.Dart → ℚ} (hf : f ∈ G.chains) :
    H.boundary (g.chainMap f) = FunOnFinite.linearMap ℚ ℚ g.vertexImage (G.boundary f) := by
  rw [eq_sum_flow hf]
  simp only [map_sum, map_smul]
  refine sum_congr rfl fun d _ => congrArg _ ?_
  rw [chainMap_flow, boundary_singleton, map_sub, FunOnFinite.linearMap_piSingle,
    FunOnFinite.linearMap_piSingle, vertexImage_tail, vertexImage_tail]
  simp only [wordImage, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact boundary_flow (g.isWalk d)

theorem chainMap_mem_cycles {f : G.Dart → ℚ} (hf : f ∈ G.cycles) :
    g.chainMap f ∈ H.cycles :=
  ⟨g.chainMap_mem f, LinearMap.mem_ker.2 (by
    rw [g.boundary_chainMap hf.1, LinearMap.mem_ker.1 hf.2, map_zero])⟩

/-- The map on cycles. -/
def cycleMap (g : WalkMap G G) : End ℚ G.cycles :=
  g.chainMap.restrict fun _ h => g.chainMap_mem_cycles h

/-- The fixed vertices less the signed crossings of the edges with their images. -/
def hopfCount (g : WalkMap G G) : ℚ :=
  (#{v | g.vertexImage v = v} : ℚ) - ∑ d, (1 / 2 : ℚ) * flow (g.word d) d

theorem trace_chainMap (g : WalkMap G G) :
    LinearMap.trace ℚ _ g.chainMap = ∑ d, (1 / 2 : ℚ) * flow (g.word d) d := by
  rw [LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ G.Dart), Matrix.trace]
  refine sum_congr rfl fun d _ => ?_
  simp [chainMap]

end WalkMap

/-- The trace of the push forward along a map of a finite set counts its fixed points. -/
theorem trace_linearMap_funOnFinite {α : Type*} [Fintype α] (p : α → α) :
    LinearMap.trace ℚ _ (FunOnFinite.linearMap ℚ ℚ p) = (#{a | p a = a} : ℚ) := by
  rw [LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ α), Matrix.trace]
  simp [FunOnFinite.linearMap_piSingle, Pi.single_apply, eq_comm,
    Finset.sum_boole]

/-- On the functions of total zero the push forward has one fixed point less. -/
theorem trace_restrict_ker_total {α : Type*} [Fintype α] [Nonempty α] (p : α → α)
    (S : Submodule ℚ (α → ℚ)) (hS : ∀ x, x ∈ S ↔ ∑ a, x a = 0)
    (hp : ∀ x ∈ S, FunOnFinite.linearMap ℚ ℚ p x ∈ S) :
    LinearMap.trace ℚ S ((FunOnFinite.linearMap ℚ ℚ p).restrict hp) = (#{a | p a = a} : ℚ) - 1 := by
  rw [← trace_linearMap_funOnFinite p,
    ← LinearMap.trace_restrict_add_trace_mapQ (FunOnFinite.linearMap ℚ ℚ p) hp]
  let ℓ : (α → ℚ) →ₗ[ℚ] ℚ := ∑ a, LinearMap.proj a
  have hℓ : ∀ x, ℓ x = ∑ a, x a := fun x => by simp [ℓ]
  obtain ⟨a₀⟩ := ‹Nonempty α›
  have hker : S = LinearMap.ker ℓ := by ext x; simp [hS, hℓ]
  have hsurj : LinearMap.range ℓ = ⊤ := LinearMap.range_eq_top.2 fun c =>
    ⟨Pi.single a₀ c, by simp [hℓ]⟩
  have h1 : finrank ℚ ((α → ℚ) ⧸ S) = 1 := by
    rw [hker, ℓ.quotKerEquivRange.finrank_eq, hsurj, finrank_top, finrank_self]
  have h2 : S.mapQ S (FunOnFinite.linearMap ℚ ℚ p) hp = LinearMap.id :=
    Submodule.linearMap_qext _ (LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply,
        LinearMap.id_apply, Submodule.Quotient.eq, hS, Pi.sub_apply, Finset.sum_sub_distrib,
        sub_eq_zero]
      simp only [FunOnFinite.linearMap_apply_apply]
      exact Finset.sum_fiberwise _ _ _)
  rw [h2, LinearMap.trace_id, h1]
  simp

/-- The trace is additive along a surjection commuting with two endomorphisms. -/
theorem trace_restrict_ker_add {V W : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup W] [Module ℚ W] (F : V →ₗ[ℚ] W) (hF : Function.Surjective F) (P : End ℚ V)
    (Q : End ℚ W) (h : ∀ a, Q (F a) = F (P a))
    (hK : ∀ a ∈ LinearMap.ker F, P a ∈ LinearMap.ker F) :
    LinearMap.trace ℚ (LinearMap.ker F) (P.restrict hK) + LinearMap.trace ℚ W Q =
      LinearMap.trace ℚ V P := by
  rw [← LinearMap.trace_restrict_add_trace_mapQ P hK,
    ← LinearMap.trace_conj' ((LinearMap.ker F).mapQ _ P hK) (F.quotKerEquivOfSurjective hF)]
  refine congrArg _ (congrArg _ (LinearMap.ext fun f => ?_))
  obtain ⟨a, rfl⟩ := hF f
  rw [LinearEquiv.conj_apply_apply, show (F.quotKerEquivOfSurjective hF).symm (F a) =
    Submodule.Quotient.mk a from (LinearEquiv.symm_apply_eq _).2 rfl]
  exact h a

/-- The trace on the quotient by the range of a map commuting with two endomorphisms. -/
theorem trace_mapQ_range_add {U V : Type*} [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] (F : U →ₗ[ℚ] V) (P : End ℚ U)
    (M : End ℚ V) (h : ∀ a, M (F a) = F (P a)) (hK : ∀ a ∈ LinearMap.ker F, P a = a)
    (hM : ∀ x ∈ LinearMap.range F, M x ∈ LinearMap.range F) :
    LinearMap.trace ℚ (V ⧸ LinearMap.range F) ((LinearMap.range F).mapQ _ M hM) +
        LinearMap.trace ℚ U P =
      LinearMap.trace ℚ V M + finrank ℚ (LinearMap.ker F) := by
  have hK' : ∀ a ∈ LinearMap.ker F.rangeRestrict, P a ∈ LinearMap.ker F.rangeRestrict :=
    fun a ha => by
      rw [LinearMap.ker_rangeRestrict] at ha ⊢
      rwa [hK a ha]
  have h₁ := trace_restrict_ker_add F.rangeRestrict F.surjective_rangeRestrict P (M.restrict hM)
    (fun a => Subtype.ext (h a)) hK'
  have h₂ := LinearMap.trace_restrict_add_trace_mapQ M hM
  have hid : P.restrict hK' = LinearMap.id := LinearMap.ext fun a => Subtype.ext <| hK a.1 (by
    rw [← LinearMap.ker_rangeRestrict]
    exact a.2)
  rw [hid, LinearMap.trace_id, LinearMap.ker_rangeRestrict] at h₁
  linarith

/-- Any two vertices are joined by an edge path. -/
def IsConnected (G : FatGraph) : Prop :=
  Nonempty G.Dart ∧ ∀ a b : G.Dart, ∃ l, G.IsWalk a l b

/-- The boundary carries the chains onto the functions of total zero. -/
theorem IsConnected.map_boundary (hG : G.IsConnected) :
    ∀ x, x ∈ G.chains.map G.boundary ↔ ∑ v, x v = 0 := by
  intro x
  constructor
  · rintro ⟨f, hf, rfl⟩
    rw [eq_sum_flow hf]
    simp only [map_sum, map_smul, boundary_singleton, Finset.sum_apply, Pi.smul_apply]
    rw [Finset.sum_comm]
    exact sum_eq_zero fun d _ => by
      simp [← Finset.mul_sum, Finset.sum_sub_distrib]
  · intro hx
    obtain ⟨a⟩ := hG.1
    have h : x = ∑ v, x v • (Pi.single v (1 : ℚ) - Pi.single (G.tail a) 1) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hx, zero_smul, sub_zero]
      exact pi_eq_sum_univ' x
    rw [h]
    refine Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ ?_
    obtain ⟨l, hl⟩ := hG.2 a v.out
    refine ⟨flow l, flow_mem_chains l, ?_⟩
    rw [boundary_flow hl]
    simp [tail, Quotient.out_eq]

/-- Only constant combinations of boundary cycles vanish. -/
theorem IsConnected.faceChain_eq_zero_iff (hG : G.IsConnected) (a : G.Face → ℚ) :
    G.faceChain a = 0 ↔ ∃ c, a = fun _ => c := by
  constructor
  · intro h
    have hτ : ∀ e, a (G.face (G.τ e)) = a (G.face e) := fun e =>
      (sub_eq_zero.1 (congrFun h e)).symm
    have hσ : ∀ e, a (G.face (G.σ e)) = a (G.face e) := fun e => by rw [face_σ, hτ]
    have hv : ∀ u v, G.SameVertex u v → a (G.face u) = a (G.face v) := fun u v huv => by
      obtain ⟨n, -, -, rfl⟩ := huv.exists_pow_eq''
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, hσ]
        exact ih ⟨n, rfl⟩
    have hw : ∀ {l : List G.Dart} {u v : G.Dart}, G.IsWalk u l v →
        a (G.face u) = a (G.face v) := by
      intro l
      induction l with
      | nil => exact fun h => hv _ _ h
      | cons x l ih => exact fun h => ((hv _ _ h.1).trans (hτ x).symm).trans (ih h.2)
    obtain ⟨d⟩ := hG.1
    refine ⟨a (G.face d), funext fun O => ?_⟩
    obtain ⟨e, rfl⟩ := Quotient.exists_rep O
    obtain ⟨l, hl⟩ := hG.2 d e
    exact (hw hl).symm
  · rintro ⟨c, rfl⟩
    ext e
    simp [faceChain]

/-- The dimension of the combinations of boundary cycles is one less than their number. -/
theorem IsConnected.finrank_range_faceChain (hG : G.IsConnected) :
    finrank ℚ (LinearMap.range G.faceChain) + 1 = Fintype.card G.Face := by
  obtain ⟨d⟩ := hG.1
  have h : finrank ℚ (LinearMap.ker G.faceChain) = 1 := by
    have : LinearMap.ker G.faceChain = ℚ ∙ (fun _ => 1 : G.Face → ℚ) := by
      ext a
      rw [LinearMap.mem_ker, hG.faceChain_eq_zero_iff, Submodule.mem_span_singleton]
      exact ⟨fun ⟨c, hc⟩ => ⟨c, by rw [hc]; ext; simp⟩, fun ⟨c, hc⟩ => ⟨c, by rw [← hc]; ext; simp⟩⟩
    rw [this, finrank_span_singleton]
    exact fun h => one_ne_zero (congrFun h (G.face d))
  have := G.faceChain.finrank_range_add_finrank_ker
  rw [h, finrank_pi] at this
  exact this

/-- **The trace on the cycles**: one less the count. -/
theorem IsConnected.trace_cycleMap (hG : G.IsConnected) (g : WalkMap G G) :
    LinearMap.trace ℚ G.cycles g.cycleMap = 1 - g.hopfCount := by
  have : Nonempty G.Vertex := hG.1.map G.tail
  let Φ : End ℚ G.chains := g.chainMap.restrict fun f _ => g.chainMap_mem f
  let B : G.chains →ₗ[ℚ] (G.Vertex → ℚ) := G.boundary.domRestrict G.chains
  have hB : ∀ f, B (Φ f) = FunOnFinite.linearMap ℚ ℚ g.vertexImage (B f) := fun f =>
    g.boundary_chainMap f.2
  have hK : ∀ f ∈ LinearMap.ker B, Φ f ∈ LinearMap.ker B := fun f hf => by
    rw [LinearMap.mem_ker] at hf ⊢
    rw [hB, hf, map_zero]
  have hR : LinearMap.range B = G.chains.map G.boundary := LinearMap.range_domRestrict _ _
  have hpres : ∀ x ∈ LinearMap.range B, FunOnFinite.linearMap ℚ ℚ g.vertexImage x ∈
      LinearMap.range B := by
    rintro _ ⟨f, rfl⟩
    exact ⟨Φ f, hB f⟩
  have h₁ := trace_restrict_ker_add B.rangeRestrict B.surjective_rangeRestrict Φ
    ((FunOnFinite.linearMap ℚ ℚ g.vertexImage).restrict hpres)
    (fun f => Subtype.ext (hB f).symm) (fun f hf => by
      rw [LinearMap.ker_rangeRestrict] at hf ⊢
      exact hK f hf)
  have h₂ : LinearMap.trace ℚ _ ((FunOnFinite.linearMap ℚ ℚ g.vertexImage).restrict hpres) =
      (#{v | g.vertexImage v = v} : ℚ) - 1 := by
    convert trace_restrict_ker_total g.vertexImage (LinearMap.range B)
      (by rw [hR]; exact hG.map_boundary) hpres
  have h₃ : LinearMap.trace ℚ _ Φ = ∑ d, (1 / 2 : ℚ) * flow (g.word d) d := by
    rw [← g.trace_chainMap]
    exact LinearMap.trace_restrict_eq_of_forall_mem G.chains g.chainMap g.chainMap_mem
  have hker : ∀ f, f ∈ LinearMap.ker B.rangeRestrict ↔ f.1 ∈ LinearMap.ker G.boundary := fun f => by
    rw [LinearMap.ker_rangeRestrict]
    rfl
  let e : LinearMap.ker B.rangeRestrict ≃ₗ[ℚ] G.cycles :=
    { toFun := fun f => ⟨f.1.1, f.1.2, (hker f.1).1 f.2⟩
      invFun := fun f => ⟨⟨f.1, f.2.1⟩, (hker ⟨f.1, f.2.1⟩).2 f.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h₄ : LinearMap.trace ℚ (LinearMap.ker B.rangeRestrict) (Φ.restrict fun f hf => by
      rw [LinearMap.ker_rangeRestrict] at hf ⊢
      exact hK f hf) = LinearMap.trace ℚ G.cycles g.cycleMap :=
    (LinearMap.trace_conj' (M := LinearMap.ker B.rangeRestrict) (N := G.cycles) _ e).symm
  rw [WalkMap.hopfCount]
  linarith

/-- **The rank of the closed surface**: twice it is the darts less twice the vertices and twice
the boundary cycles, and four. -/
theorem IsConnected.two_mul_finrank_closedCycles (hG : G.IsConnected) :
    2 * finrank ℚ G.ClosedCycles + 2 * Nat.card G.Vertex + 2 * Nat.card G.Face =
      Nat.card G.Dart + 4 := by
  have hid : (WalkMap.id G).cycleMap = LinearMap.id :=
    LinearMap.ext fun f => Subtype.ext (WalkMap.chainMap_id f.2.1)
  have h₁ := hG.trace_cycleMap (WalkMap.id G)
  rw [hid, LinearMap.trace_id, WalkMap.hopfCount] at h₁
  have hfix : ∀ v, (WalkMap.id G).vertexImage v = v := fun v => Quotient.out_eq v
  have hflow : ∀ d, flow ((WalkMap.id G).word d) d = 1 := fun d => by
    simp [flow, (G.τ_ne d).symm]
  simp only [hfix, hflow, Finset.filter_true, mul_one, Finset.sum_const, card_univ,
    nsmul_eq_mul] at h₁
  have hle : LinearMap.range G.faceChain ≤ G.cycles := by
    rintro _ ⟨a, rfl⟩
    exact faceChain_mem a
  have h₂ := ((LinearMap.range G.faceChain).comap G.cycles.subtype).finrank_quotient_add_finrank
  rw [(Submodule.comapSubtypeEquivOfLe hle).finrank_eq] at h₂
  have h₃ := hG.finrank_range_faceChain
  simp only [Nat.card_eq_fintype_card]
  have : (2 : ℚ) * finrank ℚ G.ClosedCycles + 2 * Fintype.card G.Vertex + 2 * Fintype.card G.Face =
      Fintype.card G.Dart + 4 := by
    rw [← h₃]
    have h₂' := congrArg (Nat.cast (R := ℚ)) h₂
    push_cast at h₂' ⊢
    linarith
  exact_mod_cast this

/-! ### The closed surface -/

namespace FatMap

/-- The map of chains carries every combination of boundary cycles into the one permuted by
`π`. -/
def PermutesFaces (g : FatMap G G) (π : Equiv.Perm G.Face) : Prop :=
  ∀ a, g.chainMap (G.faceChain a) = G.faceChain (FunOnFinite.linearMap ℚ ℚ π a)

variable {g : FatMap G G} {π : Equiv.Perm G.Face}

/-- The map of the closed surface's cycles. -/
def PermutesFaces.closedMap (hπ : g.PermutesFaces π) : End ℚ G.ClosedCycles :=
  Submodule.mapQ _ _ g.cycleMap fun f hf => by
    obtain ⟨a, ha⟩ := Submodule.mem_comap.1 hf
    exact ⟨FunOnFinite.linearMap ℚ ℚ π a, (hπ a).symm.trans (congrArg g.chainMap ha)⟩

theorem PermutesFaces.id : (FatMap.id G).PermutesFaces 1 := fun a => by
  refine (WalkMap.chainMap_id (faceChain_mem a).1).trans (congrArg _ ?_)
  rw [Equiv.Perm.coe_one, FunOnFinite.linearMap_id, LinearMap.id_apply]

theorem PermutesFaces.iter (hπ : g.PermutesFaces π) :
    ∀ k, (g.iter k).PermutesFaces (π ^ k)
  | 0 => PermutesFaces.id
  | k + 1 => fun a => by
    rw [iter_succ, pow_succ', Equiv.Perm.coe_mul, FunOnFinite.linearMap_comp, LinearMap.comp_apply,
      ← hπ, ← hπ.iter k a]
    exact WalkMap.chainMap_comp_apply _ _ _

theorem PermutesFaces.closedMap_iter (hπ : g.PermutesFaces π) :
    ∀ k, (hπ.iter k).closedMap = hπ.closedMap ^ k
  | 0 => Submodule.linearMap_qext _ (LinearMap.ext fun f =>
      congrArg Submodule.Quotient.mk (Subtype.ext (WalkMap.chainMap_id f.2.1)))
  | k + 1 => by
    rw [pow_succ' hπ.closedMap, ← hπ.closedMap_iter k]
    exact Submodule.linearMap_qext _ (LinearMap.ext fun f =>
      congrArg Submodule.Quotient.mk (Subtype.ext (WalkMap.chainMap_comp_apply _ _ _)))

/-- **The trace on the closed surface.** -/
theorem PermutesFaces.trace_closedMap (hG : G.IsConnected) (hπ : g.PermutesFaces π) :
    2 - LinearMap.trace ℚ G.ClosedCycles hπ.closedMap =
      g.hopfCount + #{O | π O = O} := by
  let F : (G.Face → ℚ) →ₗ[ℚ] G.cycles := G.faceChain.codRestrict G.cycles faceChain_mem
  have hker : ∀ a ∈ LinearMap.ker F, FunOnFinite.linearMap ℚ ℚ π a = a := by
    intro a ha
    obtain ⟨c, rfl⟩ := (hG.faceChain_eq_zero_iff a).1
      (congrArg Subtype.val (LinearMap.mem_ker.1 ha))
    refine funext fun O => ?_
    obtain ⟨O, rfl⟩ := π.surjective O
    simp [FunOnFinite.linearMap_apply_apply, π.injective.eq_iff, Finset.filter_eq']
  have hrange : LinearMap.range F = (LinearMap.range G.faceChain).comap G.cycles.subtype :=
    LinearMap.range_codRestrict _ _ _
  have hM : ∀ x ∈ LinearMap.range F, g.cycleMap x ∈ LinearMap.range F := by
    rintro _ ⟨a, rfl⟩
    exact ⟨FunOnFinite.linearMap ℚ ℚ π a, Subtype.ext (hπ a).symm⟩
  have h := trace_mapQ_range_add F (FunOnFinite.linearMap ℚ ℚ π) g.cycleMap
    (fun a => Subtype.ext (hπ a)) hker hM
  rw [trace_linearMap_funOnFinite π, hG.trace_cycleMap] at h
  have hone : finrank ℚ (LinearMap.ker F) = 1 := by
    have h₁ := G.faceChain.finrank_range_add_finrank_ker
    rw [LinearMap.ker_codRestrict, finrank_pi, ← hG.finrank_range_faceChain] at *
    omega
  rw [hone, Nat.cast_one] at h
  have hq : LinearMap.trace ℚ G.ClosedCycles hπ.closedMap =
      LinearMap.trace ℚ (G.cycles ⧸ LinearMap.range F)
        ((LinearMap.range F).mapQ _ g.cycleMap hM) := by
    rw [← LinearMap.trace_conj' _ (Submodule.quotEquivOfEq _ _ hrange.symm)]
    refine congrArg _ (Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_))
    rfl
  rw [hq, show (2 : ℚ) = 1 + 1 by norm_num, sub_eq_iff_eq_add]
  calc (1 : ℚ) + 1 = g.hopfCount + (1 - g.hopfCount + 1) := by ring
    _ = _ := by rw [← h]; ring_nf; congr!

/-- **An iterate with another count.**  When the closed surface has rank three or more and the
map is injective on it, the count of one of the first iterates is not minus the number of the
fixed boundary cycles. -/
theorem exists_hopfCount_ne (hG : G.IsConnected) (hπ : g.PermutesFaces π)
    (hinj : Function.Injective hπ.closedMap) (hrank : 3 ≤ finrank ℚ G.ClosedCycles) :
    ∃ k ∈ Finset.Icc 1 (finrank ℚ G.ClosedCycles),
      (g.iter k).hopfCount + #{O | (π ^ k) O = O} ≠ 0 := by
  let b := Module.finBasis ℚ G.ClosedCycles
  set A := LinearMap.toMatrix b b hπ.closedMap
  have hA : IsUnit A := by
    exact ((Module.End.isUnit_iff _).2 ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩).map
      (LinearMap.toMatrixAlgEquiv b)
  obtain ⟨k, hk, hne⟩ := Matrix.exists_trace_pow_ne_two A hA (by simpa using hrank)
  refine ⟨k, by simpa using hk, fun h => hne ?_⟩
  have ht := (hπ.iter k).trace_closedMap hG
  rw [h, hπ.closedMap_iter, sub_eq_zero, LinearMap.trace_eq_matrix_trace ℚ b,
    ← LinearMap.toMatrix_pow] at ht
  exact ht.symm

end FatMap

end FatGraph

end Surface

end
