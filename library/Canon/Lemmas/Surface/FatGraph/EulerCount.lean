/-
The Euler characteristic of a thickened fat graph.
-/
import Canon.Lemmas.SingularHomology.EulerCover
import Canon.Lemmas.Surface.FatGraph.Space
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homotopy.Contractible

/-!
# The Euler characteristic of a thickened fat graph

The thickening of a fat graph is covered by open stars of the vertices and open bands over the
edges, all contractible, which meet in one contractible band for each dart.  So its Euler
characteristic is the number of vertices less the number of edges.

* `Surface.FatGraph.two_mul_eulerCharacteristic_thickening`: twice the Euler characteristic is
  twice the number of vertices less the number of darts.
-/

noncomputable section

open Set Topology unitInterval AlgebraicTopology

namespace Surface

namespace FatGraph

variable {G : FatGraph}

/-- The vertices are the cycles of the rotation. -/
abbrev Vertex (G : FatGraph) : Type :=
  Quotient (Equiv.Perm.SameCycle.setoid G.σ)

/-- The vertex at which a dart starts. -/
def tail (G : FatGraph) (d : G.Dart) : G.Vertex :=
  Quotient.mk _ d

theorem tail_eq_iff {d e : G.Dart} : G.tail d = G.tail e ↔ G.SameVertex d e :=
  Quotient.eq

theorem tail_σ (d : G.Dart) : G.tail (G.σ d) = G.tail d :=
  tail_eq_iff.2 (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _))

theorem tail_next (d : G.Dart) : G.tail (G.next d) = G.tail (G.τ d) :=
  G.tail_σ _

/-- All darts of one vertex start at one point of the thickening. -/
theorem mk_zero_eq_of_tail_eq {d e : G.Dart} (h : G.tail d = G.tail e) :
    Thickening.mk d 0 0 = Thickening.mk e 0 0 := by
  have hstep : ∀ d, Thickening.mk d 0 0 = Thickening.mk (G.σ d) 0 0 := fun d => by
    refine (Quot.sound (StripGlue.bottom d 0)).trans ?_
    rw [unitInterval.symm_zero]
    refine (Quot.sound (StripGlue.side (G.τ d) 0)).trans ?_
    rw [next, G.τ_τ]
    rfl
  obtain ⟨i, rfl⟩ := (tail_eq_iff.1 h).exists_nat_pow_eq
  clear h
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, ← hstep]; exact ih

/-- The part of the thickening given by a condition on the strips which is compatible with the
gluing. -/
def region (p : G.Dart × I × NNReal → Prop) (hp : ∀ a b, G.StripGlue a b → (p a ↔ p b)) :
    Set G.Thickening :=
  {q | Quot.lift p (fun a b h => propext (hp a b h)) q}

variable {p : G.Dart × I × NNReal → Prop}

theorem isOpen_region (hp : ∀ a b, G.StripGlue a b → (p a ↔ p b)) (hopen : IsOpen {a | p a}) :
    IsOpen (region p hp) :=
  isQuotientMap_quot_mk.isOpen_preimage.1 hopen

/-- The middle to which a point of a strip is pulled: near the ends `a` and `1 - a`. -/
def pullCentre (a : ℝ) (t : I) : ℝ :=
  a + (1 - 2 * a) * (projIcc (0 : ℝ) 1 zero_le_one (3 * (t : ℝ) - 1) : ℝ)

/-- A point of a strip pulled to the middle on the bottom. -/
def pull (a : ℝ) (s : I) (q : G.Dart × I × NNReal) : G.Dart × I × NNReal :=
  (q.1, projIcc 0 1 zero_le_one ((1 - (s : ℝ)) * pullCentre a q.2.1 + (s : ℝ) * (q.2.1 : ℝ)),
    ⟨s, s.2.1⟩ * q.2.2)

theorem pullCentre_of_le (a : ℝ) {t : I} (h : (t : ℝ) ≤ 1 / 3) : pullCentre a t = a := by
  rw [pullCentre, projIcc_of_le_left _ (by linarith)]
  simp

theorem pullCentre_of_ge (a : ℝ) {t : I} (h : 2 / 3 ≤ (t : ℝ)) : pullCentre a t = 1 - a := by
  rw [pullCentre, projIcc_of_right_le _ (by linarith)]
  simp
  ring

theorem pullCentre_mem {a : ℝ} (ha' : a ≤ 1 / 2) (t : I) : pullCentre a t ∈ Icc a (1 - a) := by
  have := (projIcc (0 : ℝ) 1 zero_le_one (3 * (t : ℝ) - 1)).2
  constructor <;> rw [pullCentre] <;> nlinarith [this.1, this.2]

theorem pullCentre_symm (a : ℝ) (t : I) : pullCentre a (σ t) = 1 - pullCentre a t := by
  have : (projIcc (0 : ℝ) 1 zero_le_one (3 * (σ t : ℝ) - 1) : ℝ) =
      1 - projIcc (0 : ℝ) 1 zero_le_one (3 * (t : ℝ) - 1) := by
    rw [unitInterval.coe_symm_eq]
    simp only [projIcc]
    rcases le_total (3 * (t : ℝ) - 1) 0 with h | h
    · rw [min_eq_left (show (1 : ℝ) ≤ _ by linarith), max_eq_right zero_le_one,
        max_eq_left ((min_le_right _ _).trans h), sub_zero]
    rcases le_total (3 * (t : ℝ) - 1) 1 with h' | h'
    · rw [min_eq_right (show (3 * (1 - (t : ℝ)) - 1) ≤ 1 by linarith), min_eq_right h',
        max_eq_right h, max_eq_right (show (0 : ℝ) ≤ 3 * (1 - (t : ℝ)) - 1 by linarith)]
      ring
    · rw [min_eq_right (show (3 * (1 - (t : ℝ)) - 1) ≤ 1 by linarith), min_eq_left h',
        max_eq_right zero_le_one,
        max_eq_left (show 3 * (1 - (t : ℝ)) - 1 ≤ (0 : ℝ) by linarith), sub_self]
  rw [pullCentre, pullCentre, this]
  ring

/-- Pulling keeps to the strips between the end and the middle. -/
theorem pull_mem {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) (s : I) (q : G.Dart × I × NNReal) :
    (1 - (s : ℝ)) * pullCentre a q.2.1 + (s : ℝ) * (q.2.1 : ℝ) ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := pullCentre_mem ha' q.2.1
  exact convex_Icc 0 1 ⟨ha.trans h1, by linarith⟩ q.2.1.2 (by linarith [s.2.2]) s.2.1
    (sub_add_cancel 1 (s : ℝ))

theorem coe_pull {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) (s : I) (q : G.Dart × I × NNReal) :
    ((pull a s q).2.1 : ℝ) = (1 - (s : ℝ)) * pullCentre a q.2.1 + (s : ℝ) * (q.2.1 : ℝ) := by
  rw [pull, projIcc_of_mem _ (pull_mem ha ha' s q)]

theorem pull_one (a : ℝ) (q : G.Dart × I × NNReal) : pull a 1 q = q := by
  obtain ⟨d, t, y⟩ := q
  simp [pull, projIcc_val]
  exact one_mul y

theorem pull_zero {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) (q : G.Dart × I × NNReal) :
    pull a 0 q = (q.1, ⟨pullCentre a q.2.1, ⟨ha.trans (pullCentre_mem ha' _).1,
      (pullCentre_mem ha' _).2.trans (by linarith)⟩⟩, 0) := by
  refine Prod.ext rfl (Prod.ext (Subtype.ext ?_) ?_)
  · rw [coe_pull ha ha']
    simp
  · simp [pull]
    exact zero_mul _

/-- A part compatible with pulling, which pulls to one point, is contractible. -/
theorem contractibleSpace_region (hp : ∀ a b, G.StripGlue a b → (p a ↔ p b))
    (hopen : IsOpen {a | p a}) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2)
    (hstay : ∀ s q, p q → p (pull a s q)) (hside : a = 0 ∨ ∀ d y, ¬ p (d, 1, y))
    (hpoint : ∀ q q', p q → p q' →
      Quot.mk G.StripGlue (pull a 0 q) = Quot.mk G.StripGlue (pull a 0 q'))
    (hne : ∃ q, p q) : ContractibleSpace (region p hp) := by
  set W := region p hp
  let π : {q // p q} → W := fun q => ⟨Quot.mk _ q.1, q.2⟩
  have hπ : IsQuotientMap π :=
    (isQuotientMap_quot_mk (r := G.StripGlue)).restrictPreimage_isOpen (isOpen_region hp hopen)
  let H : C({q // p q} × I, W) := ⟨fun x => π ⟨pull a x.2 x.1.1, hstay _ _ x.1.2⟩, by
    refine hπ.continuous.comp (Continuous.subtype_mk ?_ _)
    unfold pull pullCentre
    fun_prop⟩
  have hglue : ∀ x y, Relation.EqvGen G.StripGlue x y → (p x ↔ p y) ∧ (p x → ∀ s,
      Quot.mk G.StripGlue (pull a s x) = Quot.mk G.StripGlue (pull a s y)) := by
    intro x y hxy
    induction hxy with
    | refl x => exact ⟨Iff.rfl, fun _ _ => rfl⟩
    | symm x y _ ih => exact ⟨ih.1.symm, fun hy s => (ih.2 (ih.1.2 hy) s).symm⟩
    | trans x y z _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun hx s => (ih.2 hx s).trans (ih'.2 (ih.1.1 hx) s)⟩
    | rel x y hxy =>
      refine ⟨hp x y hxy, fun hx s => ?_⟩
      cases hxy with
      | bottom d t =>
        have h0 : pull a s (d, t, (0 : NNReal)) = (d, (pull a s (d, t, 0)).2.1, 0) :=
          Prod.ext rfl (Prod.ext rfl (mul_zero _))
        have h1 : pull a s (G.τ d, σ t, (0 : NNReal)) =
            (G.τ d, σ (pull a s (d, t, 0)).2.1, 0) := by
          refine Prod.ext rfl (Prod.ext (Subtype.ext ?_) (mul_zero _))
          rw [coe_pull ha ha', pullCentre_symm, unitInterval.coe_symm_eq, unitInterval.coe_symm_eq,
            coe_pull ha ha']
          ring
        rw [h0, h1]
        exact Quot.sound (StripGlue.bottom d _)
      | side d y =>
        rcases hside with rfl | hno
        · have h0 : pull 0 s (d, (1 : I), y) = (d, 1, ⟨s, s.2.1⟩ * y) := by
            refine Prod.ext rfl (Prod.ext (Subtype.ext ?_) rfl)
            rw [coe_pull le_rfl (by norm_num), pullCentre_of_ge _ (by norm_num)]
            simp
          have h1 : pull 0 s (G.next d, (0 : I), y) = (G.next d, 0, ⟨s, s.2.1⟩ * y) := by
            refine Prod.ext rfl (Prod.ext (Subtype.ext ?_) rfl)
            rw [coe_pull le_rfl (by norm_num), pullCentre_of_le _ (by norm_num)]
            simp
          rw [h0, h1]
          exact Quot.sound (StripGlue.side d _)
        · exact absurd hx (hno d y)
  let K : W → C(I, W) := fun w => H.curry (Function.surjInv hπ.surjective w)
  have hKπ : ∀ q, K (π q) = H.curry q := fun q => by
    ext s
    have he := Function.surjInv_eq hπ.surjective (π q)
    have heq := Quot.eqvGen_exact (congrArg Subtype.val he)
    exact (hglue _ _ heq).2 (Function.surjInv hπ.surjective (π q)).2 s
  have hK : Continuous K := hπ.continuous_iff.2 (by
    rw [show K ∘ π = H.curry from funext hKπ]
    exact H.curry.continuous)
  have hU := ContinuousMap.continuous_uncurry_of_continuous ⟨K, hK⟩
  obtain ⟨q₀, hq₀⟩ := hne
  let w₀ : W := ⟨Quot.mk _ (pull a 0 q₀), hstay 0 q₀ hq₀⟩
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨w₀, ⟨ContinuousMap.Homotopy.symm
    { toFun := fun x => K x.2 x.1
      continuous_toFun := hU.comp continuous_swap
      map_zero_left := fun w => ?_
      map_one_left := fun w => ?_ }⟩⟩
  · obtain ⟨q, rfl⟩ := hπ.surjective w
    rw [hKπ]
    exact Subtype.ext (hpoint q q₀ q.2 hq₀)
  · obtain ⟨q, rfl⟩ := hπ.surjective w
    rw [hKπ]
    exact Subtype.ext (congrArg (Quot.mk _) (pull_one a q.1))

/-- The conditions for the stars of vertices, the bands over edges and the bands at darts. -/
theorem isOpen_between (A : Set G.Dart) (l r : ℝ) :
    IsOpen {q : G.Dart × I × NNReal | q.1 ∈ A ∧ l < (q.2.1 : ℝ) ∧ (q.2.1 : ℝ) < r} :=
  ((isOpen_discrete A).preimage continuous_fst).inter
    ((isOpen_Ioo (a := l) (b := r)).preimage
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))

/-- The star of a vertex. -/
def NearVertex (v : G.Vertex) (q : G.Dart × I × NNReal) : Prop :=
  (G.tail q.1 = v ∧ (q.2.1 : ℝ) < 1 / 3) ∨ (G.tail (G.τ q.1) = v ∧ 2 / 3 < (q.2.1 : ℝ))

/-- The band over an edge. -/
def NearEdge (k : G.Dart) (q : G.Dart × I × NNReal) : Prop :=
  (q.1 = k ∨ q.1 = G.τ k) ∧ 1 / 6 < (q.2.1 : ℝ) ∧ (q.2.1 : ℝ) < 5 / 6

/-- The band at a dart. -/
def NearDart (k : G.Dart) (q : G.Dart × I × NNReal) : Prop :=
  (q.1 = k ∧ 1 / 6 < (q.2.1 : ℝ) ∧ (q.2.1 : ℝ) < 1 / 3) ∨
    (q.1 = G.τ k ∧ 2 / 3 < (q.2.1 : ℝ) ∧ (q.2.1 : ℝ) < 5 / 6)

theorem nearVertex_glue (v : G.Vertex) :
    ∀ a b, G.StripGlue a b → (NearVertex v a ↔ NearVertex v b) := by
  rintro _ _ (⟨d, t⟩ | ⟨d, y⟩)
  · simp only [NearVertex, G.τ_τ, unitInterval.coe_symm_eq]
    constructor <;> rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · exact .inr ⟨h, by linarith⟩
    · exact .inl ⟨h, by linarith⟩
    · exact .inr ⟨h, by linarith⟩
    · exact .inl ⟨h, by linarith⟩
  · simp only [NearVertex, tail_next]
    constructor <;> rintro (⟨h, h'⟩ | ⟨h, h'⟩) <;> norm_num at h' <;> norm_num <;> exact h

theorem nearEdge_glue (k : G.Dart) :
    ∀ a b, G.StripGlue a b → (NearEdge k a ↔ NearEdge k b) := by
  rintro _ _ (⟨d, t⟩ | ⟨d, y⟩)
  · simp only [NearEdge, unitInterval.coe_symm_eq]
    constructor <;> rintro ⟨h, h1, h2⟩
    · exact ⟨h.symm.imp (fun h => by rw [h, G.τ_τ]) (fun h => by rw [h]), by linarith, by linarith⟩
    · refine ⟨h.symm.imp (fun h => ?_) (fun h => ?_), by linarith, by linarith⟩
      · rw [← G.τ_τ d, h, G.τ_τ]
      · rw [← h, G.τ_τ]
  · simp only [NearEdge]
    constructor <;> rintro ⟨-, h1, h2⟩ <;> simp only
        [Set.Icc.coe_one, Set.Icc.coe_zero] at h1 h2 <;>
      linarith

theorem nearDart_glue (k : G.Dart) :
    ∀ a b, G.StripGlue a b → (NearDart k a ↔ NearDart k b) := by
  rintro _ _ (⟨d, t⟩ | ⟨d, y⟩)
  · simp only [NearDart, unitInterval.coe_symm_eq]
    constructor <;> rintro (⟨h, h1, h2⟩ | ⟨h, h1, h2⟩)
    · exact .inr ⟨by rw [h], by linarith, by linarith⟩
    · exact .inl ⟨by rw [h, G.τ_τ], by linarith, by linarith⟩
    · exact .inr ⟨by rw [← h, G.τ_τ], by linarith, by linarith⟩
    · exact .inl ⟨by rw [← G.τ_τ d, h, G.τ_τ], by linarith, by linarith⟩
  · simp only [NearDart]
    constructor <;> rintro (⟨-, h1, h2⟩ | ⟨-, h1, h2⟩) <;> norm_num at h1 <;> norm_num at h2

theorem isOpen_nearVertex (v : G.Vertex) : IsOpen {q | NearVertex v q} := by
  convert (isOpen_between {d | G.tail d = v} (-1) (1 / 3)).union
    (isOpen_between {d | G.tail (G.τ d) = v} (2 / 3) 2) using 1
  ext q
  constructor
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · exact .inl ⟨h, by linarith [q.2.1.2.1], h'⟩
    · exact .inr ⟨h, h', by linarith [q.2.1.2.2]⟩
  · rintro (⟨h, -, h'⟩ | ⟨h, h', -⟩)
    exacts [.inl ⟨h, h'⟩, .inr ⟨h, h'⟩]

theorem isOpen_nearEdge (k : G.Dart) : IsOpen {q | NearEdge k q} :=
  isOpen_between {d | d = k ∨ d = G.τ k} _ _

theorem isOpen_nearDart (k : G.Dart) : IsOpen {q | NearDart k q} :=
  (isOpen_between {d | d = k} _ _).union (isOpen_between {d | d = G.τ k} _ _)

theorem contractibleSpace_nearVertex (v : G.Vertex) :
    ContractibleSpace (region _ (nearVertex_glue v)) := by
  refine contractibleSpace_region _ (isOpen_nearVertex v) le_rfl (by norm_num) ?_ (.inl rfl) ?_ ?_
  · rintro s q (⟨h, h'⟩ | ⟨h, h'⟩)
    · refine .inl ⟨h, ?_⟩
      rw [coe_pull le_rfl (by norm_num), pullCentre_of_le _ h'.le]
      nlinarith [s.2.1, s.2.2, q.2.1.2.1]
    · refine .inr ⟨h, ?_⟩
      rw [coe_pull le_rfl (by norm_num), pullCentre_of_ge _ h'.le]
      nlinarith [s.2.1, s.2.2, q.2.1.2.2]
  · have key : ∀ q, NearVertex v q → ∃ d, G.tail d = v ∧
        Quot.mk G.StripGlue (pull 0 0 q) = Thickening.mk d 0 0 := by
      rintro q (⟨h, h'⟩ | ⟨h, h'⟩)
      · refine ⟨q.1, h, congrArg _ ?_⟩
        rw [pull_zero le_rfl (by norm_num)]
        exact Prod.ext rfl (Prod.ext (Subtype.ext (pullCentre_of_le _ h'.le)) rfl)
      · refine ⟨G.τ q.1, h, ?_⟩
        have he : pull 0 0 q = (q.1, 1, 0) := by
          rw [pull_zero le_rfl (by norm_num)]
          exact Prod.ext rfl (Prod.ext (Subtype.ext
              ((pullCentre_of_ge _ h'.le).trans (sub_zero 1))) rfl)
        rw [he]
        refine (Quot.sound (StripGlue.bottom q.1 1)).trans ?_
        rw [unitInterval.symm_one]
        rfl
    intro q q' hq hq'
    obtain ⟨d, hd, h⟩ := key q hq
    obtain ⟨d', hd', h'⟩ := key q' hq'
    exact h.trans ((mk_zero_eq_of_tail_eq (hd.trans hd'.symm)).trans h'.symm)
  · obtain ⟨d, rfl⟩ := Quotient.exists_rep v
    exact ⟨(d, 0, 0), .inl ⟨rfl, by norm_num⟩⟩

theorem contractibleSpace_nearEdge (k : G.Dart) :
    ContractibleSpace (region _ (nearEdge_glue k)) := by
  refine contractibleSpace_region _ (isOpen_nearEdge k) (a := 1 / 2) (by norm_num) le_rfl ?_
    (.inr fun d y h => by have := h.2.2; norm_num at this) ?_
    ⟨(k, ⟨1 / 2, by norm_num, by norm_num⟩, 0), .inl rfl, by norm_num, by norm_num⟩
  · rintro s q ⟨h, h1, h2⟩
    refine ⟨h, ?_, ?_⟩ <;> rw [coe_pull (by norm_num) le_rfl] <;>
      simp only [pullCentre] <;> norm_num <;> nlinarith [s.2.1, s.2.2]
  · have key : ∀ q, NearEdge k q → Quot.mk G.StripGlue (pull (1 / 2) 0 q) =
        Thickening.mk k ⟨1 / 2, by norm_num, by norm_num⟩ 0 := by
      rintro ⟨d, t, y⟩ ⟨h, -, -⟩
      have he : pull (1 / 2) 0 (d, t, y) = (d, ⟨1 / 2, by norm_num, by norm_num⟩, 0) := by
        rw [pull_zero (by norm_num) le_rfl]
        exact Prod.ext rfl (Prod.ext (Subtype.ext (by simp [pullCentre])) rfl)
      rw [he]
      rcases h with rfl | rfl
      · rfl
      · refine (Quot.sound (StripGlue.bottom _ _)).trans ?_
        rw [G.τ_τ]
        exact congrArg (fun t => Thickening.mk k t 0) (Subtype.ext (by norm_num))
    exact fun q q' hq hq' => (key q hq).trans (key q' hq').symm

theorem contractibleSpace_nearDart (k : G.Dart) :
    ContractibleSpace (region _ (nearDart_glue k)) := by
  refine contractibleSpace_region _ (isOpen_nearDart k) (a := 1 / 4) (by norm_num) (by norm_num) ?_
    (.inr fun d y h => by rcases h with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;> norm_num at h1 h2) ?_
    ⟨(k, ⟨1 / 4, by norm_num, by norm_num⟩, 0), .inl ⟨rfl, by norm_num, by norm_num⟩⟩
  · rintro s q (⟨h, h1, h2⟩ | ⟨h, h1, h2⟩)
    · refine .inl ⟨h, ?_, ?_⟩ <;> rw [coe_pull (by norm_num) (by norm_num),
          pullCentre_of_le _ h2.le] <;>
        nlinarith [s.2.1, s.2.2]
    · refine .inr ⟨h, ?_, ?_⟩ <;> rw [coe_pull (by norm_num) (by norm_num),
          pullCentre_of_ge _ h1.le] <;>
        nlinarith [s.2.1, s.2.2]
  · have key : ∀ q, NearDart k q → Quot.mk G.StripGlue (pull (1 / 4) 0 q) =
        Thickening.mk k ⟨1 / 4, by norm_num, by norm_num⟩ 0 := by
      rintro ⟨d, t, y⟩ (⟨rfl, -, h⟩ | ⟨rfl, h, -⟩)
      · rw [pull_zero (by norm_num) (by norm_num)]
        exact congrArg _ (Prod.ext rfl (Prod.ext (Subtype.ext (pullCentre_of_le _ h.le)) rfl))
      · rw [pull_zero (by norm_num) (by norm_num)]
        refine (Quot.sound (StripGlue.bottom _ _)).trans ?_
        rw [G.τ_τ]
        refine congrArg (fun t => Thickening.mk k t 0) (Subtype.ext ?_)
        rw [unitInterval.coe_symm_eq]
        simp only [pullCentre_of_ge _ h.le]
        norm_num
    exact fun q q' hq hq' => (key q hq).trans (key q' hq').symm

/-- Twice the Euler characteristic of the thickening is twice the number of vertices less the
number of darts. -/
theorem two_mul_eulerCharacteristic_thickening (G : FatGraph) :
    2 * eulerCharacteristic G.Thickening = 2 * (Nat.card G.Vertex : ℤ) - Nat.card G.Dart := by
  classical
  let e := Fintype.equivFin G.Dart
  let E : Type := {d : G.Dart // e d < e (G.τ d)}
  have hne : ∀ d, e d < e (G.τ d) ∨ e (G.τ d) < e d := fun d =>
    lt_or_gt_of_ne fun h => G.τ_ne d (e.injective h).symm
  let f : {d : G.Dart // ¬ e d < e (G.τ d)} ≃ E :=
    { toFun := fun d => ⟨G.τ d.1, by rw [G.τ_τ]; exact (hne d.1).resolve_left d.2⟩
      invFun := fun d => ⟨G.τ d.1, by rw [G.τ_τ]; exact d.2.le.not_gt⟩
      left_inv := fun d => Subtype.ext (G.τ_τ _)
      right_inv := fun d => Subtype.ext (G.τ_τ _) }
  have hcard : Nat.card G.Dart = 2 * Nat.card E := by
    rw [← Nat.card_congr (Equiv.sumCompl fun d => e d < e (G.τ d)), Nat.card_sum,
      Nat.card_congr f, two_mul]
  have : Finite G.Vertex := Quotient.finite _
  have := fun v : G.Vertex => contractibleSpace_nearVertex v
  have := fun k : E => contractibleSpace_nearEdge k.1
  have := fun k : G.Dart => contractibleSpace_nearDart k
  rw [eulerCharacteristic_eq_of_homeomorph_of_contractible_cover (Homeomorph.refl G.Thickening)
    (fun v => region _ (nearVertex_glue v)) (fun k : E => region _ (nearEdge_glue k.1))
    (fun k => region _ (nearDart_glue k)) (fun v => isOpen_region _ (isOpen_nearVertex v))
    (fun k => isOpen_region _ (isOpen_nearEdge k.1))
    (fun k => isOpen_region _ (isOpen_nearDart k)) ?_ ?_ ?_ ?_ ?_, hcard]
  · push_cast
    ring
  · rintro v v' ⟨q⟩ (⟨h, h1⟩ | ⟨h, h1⟩) (⟨h', h1'⟩ | ⟨h', h1'⟩)
    all_goals first | exact h.symm.trans h' | linarith
  · rintro ⟨k, hk⟩ ⟨k', hk'⟩ ⟨q⟩ ⟨h, -⟩ ⟨h', -⟩
    refine Subtype.ext ?_
    change q.1 = k ∨ q.1 = G.τ k at h
    change q.1 = k' ∨ q.1 = G.τ k' at h'
    change k = k'
    rcases h with h | h <;> rcases h' with h' | h' <;> have he := h.symm.trans h'
    · exact he
    · exact absurd (show e k' < e k by rw [he]; exact hk') (by
        rw [← G.τ_τ k', ← he]; exact hk.not_gt)
    · exact absurd (show e k < e k' by rw [← he]; exact hk) (by
        rw [← G.τ_τ k, he]; exact hk'.not_gt)
    · rw [← G.τ_τ k, he, G.τ_τ]
  · rintro k k' ⟨q⟩ (⟨h, h1, h2⟩ | ⟨h, h1, h2⟩) (⟨h', h1', h2'⟩ | ⟨h', h1', h2'⟩)
    all_goals first | linarith | exact h.symm.trans h' | rw [← G.τ_τ k, h.symm.trans h', G.τ_τ]
  · refine eq_univ_of_forall ?_
    rintro ⟨d, t, y⟩
    rcases lt_or_ge (t : ℝ) (1 / 3) with h | h
    · exact .inl (mem_iUnion.2 ⟨G.tail d, .inl ⟨rfl, h⟩⟩)
    rcases lt_or_ge (2 / 3 : ℝ) t with h' | h'
    · exact .inl (mem_iUnion.2 ⟨G.tail (G.τ d), .inr ⟨rfl, h'⟩⟩)
    refine .inr (mem_iUnion.2 ?_)
    have hb : 1 / 6 < (t : ℝ) ∧ (t : ℝ) < 5 / 6 := ⟨by linarith, by linarith⟩
    rcases hne d with hd | hd
    · exact ⟨⟨d, hd⟩, .inl rfl, hb⟩
    · exact ⟨⟨G.τ d, by rwa [G.τ_τ]⟩, .inr (G.τ_τ d).symm, hb⟩
  · ext ⟨d, t, y⟩
    constructor
    · rintro ⟨hv, hk⟩
      obtain ⟨v, hv⟩ := mem_iUnion.1 hv
      obtain ⟨k, -, h1, h2⟩ := mem_iUnion.1 hk
      rcases hv with ⟨-, h⟩ | ⟨-, h⟩
      · exact mem_iUnion.2 ⟨d, .inl ⟨rfl, h1, h⟩⟩
      · exact mem_iUnion.2 ⟨G.τ d, .inr ⟨(G.τ_τ d).symm, h, h2⟩⟩
    · intro hk
      obtain ⟨k, hk⟩ := mem_iUnion.1 hk
      refine ⟨mem_iUnion.2 ?_, mem_iUnion.2 ?_⟩
      · rcases hk with ⟨-, -, h⟩ | ⟨-, h, -⟩
        exacts [⟨G.tail d, .inl ⟨rfl, h⟩⟩, ⟨G.tail (G.τ d), .inr ⟨rfl, h⟩⟩]
      · have hb : 1 / 6 < (t : ℝ) ∧ (t : ℝ) < 5 / 6 := by
          rcases hk with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
          exacts [⟨h1, h2.trans (by norm_num)⟩, ⟨lt_trans (by norm_num) h1, h2⟩]
        rcases hne d with hd | hd
        · exact ⟨⟨d, hd⟩, .inl rfl, hb⟩
        · exact ⟨⟨G.τ d, by rwa [G.τ_τ]⟩, .inr (G.τ_τ d).symm, hb⟩

end FatGraph

end Surface

end
