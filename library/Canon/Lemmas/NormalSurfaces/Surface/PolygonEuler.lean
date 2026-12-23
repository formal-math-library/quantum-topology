/-
The Euler characteristic of a union of polygons of a presentation.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.Lemmas.CWComplex.EulerPoincare
import Canon.Lemmas.SingularHomology.EulerCover
import Canon.Lemmas.Surface.PolygonSurface.Basic
import Canon.Lemmas.Topology.CubeDisc

/-!
# The Euler characteristic of a union of polygons

Some of the polygons of a presentation of a Hausdorff space cover a closed subset.  Their
corners, their edges and their open discs are the cells of a finite CW complex on it, so its
Euler characteristic in singular homology is the number of corners' images, less the number of
edges, plus the number of polygons.  An edge inside the union has two sides in it, an edge on its
border one.

* `NormalSurfaces.two_mul_eulerCharacteristic_carrier`: the count.
-/

open Set Metric Topology AlgebraicTopology Surface Canon.CubeBall

namespace NormalSurfaces

/-- A map of a compact set is a homeomorphism on a part of it whose points share their values
with no other. -/
theorem continuousOn_symm_of_separated {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [T2Space β] (e : PartialEquiv α β) {K : Set α} (hK : IsCompact K) (hsK : e.source ⊆ K)
    (hc : ContinuousOn e K) (hsep : ∀ x ∈ e.source, ∀ y ∈ K, e y = e x → y = x) :
    ContinuousOn e.symm e.target := by
  refine continuousOn_iff_isClosed.2 fun C hC =>
    ⟨e '' (K ∩ C), ((hK.inter_right hC).image_of_continuousOn
      (hc.mono inter_subset_left)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, hyt⟩
    exact ⟨⟨e.symm y, ⟨hsK (e.map_target hyt), hy⟩, e.right_inv hyt⟩, hyt⟩
  · rintro ⟨⟨z, ⟨hzK, hzC⟩, rfl⟩, hyt⟩
    refine ⟨?_, hyt⟩
    rw [mem_preimage, ← hsep _ (e.map_target hyt) z hzK (e.right_inv hyt).symm]
    exact hzC

variable {X : Type} [TopologicalSpace X] {ι : Type} (P : PolygonPresentation X ι) (κ : Set ι)

/-- The union of the polygons in `κ`. -/
def carrier : Set X :=
  {x | ∃ i ∈ κ, ∃ z ∈ closedBall (0 : ℂ) 1, P.map i z = x}

/-- The images of the corners of the polygons in `κ`. -/
def cornerSet : Set X :=
  {x | ∃ s : P.Side, s.1 ∈ κ ∧ P.point s 0 = x}

/-- One side for each edge of the polygons in `κ`. -/
noncomputable def edgeSides [Finite ι] : Set P.Side :=
  {s | s.1 ∈ κ ∧
    ((P.partner s).1 ∈ κ → Finite.equivFin P.Side s < Finite.equivFin P.Side (P.partner s))}

variable {P κ}

/-- An inner point of a polygon is on no side. -/
theorem map_ne_point {i : ι} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (s : P.Side) (t : ℝ) :
    P.map i z ≠ P.point s t := fun h => by
  obtain ⟨-, hw⟩ := P.interior_inj i z hz s.1 _ (rim_mem_closedBall _ _) h.symm
  rw [← hw, mem_ball_zero_iff, norm_rim] at hz
  exact lt_irrefl _ hz

/-- Every side in `κ` runs along one of the chosen sides. -/
theorem exists_edgeSide [Finite ι] {s : P.Side} (hs : s.1 ∈ κ) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    ∃ e ∈ edgeSides P κ, ∃ v ∈ Icc (0 : ℝ) 1, P.point e v = P.point s u := by
  by_cases h : s ∈ edgeSides P κ
  · exact ⟨s, h, u, hu, rfl⟩
  · have h' : (P.partner s).1 ∈ κ ∧
        ¬ Finite.equivFin P.Side s < Finite.equivFin P.Side (P.partner s) := by
      by_contra h'
      exact h ⟨hs, fun hp => by_contra fun hn => h' ⟨hp, hn⟩⟩
    have hlt : Finite.equivFin P.Side (P.partner s) < Finite.equivFin P.Side s :=
      lt_of_le_of_ne (not_lt.1 h'.2) ((Equiv.injective _).ne (P.partner_ne s))
    exact ⟨P.partner s, ⟨h'.1, fun _ => by rwa [P.partner_partner]⟩, _,
      turnParam_mem_Icc.2 hu, (P.point_partner s hu).symm⟩

/-- The cells: corners' images, edges and polygons. -/
def carrierCell [Finite ι] (P : PolygonPresentation X ι) (κ : Set ι) : ℕ → Type
  | 0 => cornerSet P κ
  | 1 => edgeSides P κ
  | 2 => κ
  | _ + 3 => Empty

/-- The point of a side at a point of the segment `[-1, 1]`. -/
noncomputable def edgeMap (s : P.Side) (y : Fin 1 → ℝ) : X :=
  P.point s ((y 0 + 1) / 2)

/-- A point of the square read in a polygon. -/
noncomputable def faceMap (P : PolygonPresentation X ι) (i : ι) (y : Fin 2 → ℝ) : X :=
  P.map i (cubeToDisc y)

/-- The parameter of an inner point of the segment. -/
theorem edgeParam_mem_Ioo {y : Fin 1 → ℝ} (hy : y ∈ ball (0 : Fin 1 → ℝ) 1) :
    (y 0 + 1) / 2 ∈ Ioo (0 : ℝ) 1 := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos, Fin.forall_fin_one, Real.norm_eq_abs,
    abs_lt] at hy
  constructor <;> linarith [hy.1, hy.2]

/-- The parameter of a point of the segment. -/
theorem edgeParam_mem_Icc {y : Fin 1 → ℝ} (hy : y ∈ closedBall (0 : Fin 1 → ℝ) 1) :
    (y 0 + 1) / 2 ∈ Icc (0 : ℝ) 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one, Fin.forall_fin_one,
    Real.norm_eq_abs, abs_le] at hy
  constructor <;> linarith [hy.1, hy.2]

/-- An inner point of an edge shares its image with no other of the closed edge. -/
theorem edgeMap_eq (s : P.Side) {x y : Fin 1 → ℝ} (hx : x ∈ ball (0 : Fin 1 → ℝ) 1)
    (hy : y ∈ closedBall (0 : Fin 1 → ℝ) 1) (h : edgeMap s y = edgeMap s x) : y = x := by
  rcases P.point_eq_point (edgeParam_mem_Ioo hx) (edgeParam_mem_Icc hy) h with
    ⟨-, h'⟩ | ⟨h', -⟩
  · funext j
    rw [Fin.fin_one_eq_zero j]
    linarith
  · exact (P.partner_ne s h'.symm).elim

/-- An inner point of a polygon shares its image with no other of the polygon. -/
theorem faceMap_eq (i : ι) {x y : Fin 2 → ℝ} (hx : x ∈ ball (0 : Fin 2 → ℝ) 1)
    (hy : y ∈ closedBall (0 : Fin 2 → ℝ) 1) (h : faceMap P i y = faceMap P i x) : y = x := by
  rw [mem_ball_zero_iff, ← norm_cubeToDisc, ← mem_ball_zero_iff] at hx
  rw [mem_closedBall_zero_iff, ← norm_cubeToDisc, ← mem_closedBall_zero_iff] at hy
  exact cubeToDisc.injective (P.interior_inj i _ hx i _ hy h).2

/-- The characteristic maps. -/
noncomputable def carrierMap [Finite ι] (P : PolygonPresentation X ι) (κ : Set ι) :
    (n : ℕ) → carrierCell P κ n → PartialEquiv (Fin n → ℝ) X
  | 0, v =>
    { toFun := fun _ => v.1
      invFun := fun _ => 0
      source := ball 0 1
      target := {v.1}
      map_source' := fun _ _ => rfl
      map_target' := fun _ _ => mem_ball_self one_pos
      left_inv' := fun _ _ => Subsingleton.elim _ _
      right_inv' := fun _ h => h.symm }
  | 1, s =>
    InjOn.toPartialEquiv (edgeMap s.1) (ball 0 1) fun _ hx _ hy h =>
      edgeMap_eq s.1 hy (ball_subset_closedBall hx) h
  | 2, i =>
    InjOn.toPartialEquiv (faceMap P i.1) (ball 0 1) fun _ hx _ hy h =>
      faceMap_eq i.1 hy (ball_subset_closedBall hx) h
  | _ + 3, e => e.elim

variable [Finite ι]

/-- Each characteristic map is continuous on its closed cell. -/
theorem continuousOn_carrierMap :
    ∀ n i, ContinuousOn (carrierMap P κ n i) (closedBall 0 1)
  | 0, v => continuousOn_const (c := v.1)
  | 1, s => ((P.continuous_point s.1).comp (by fun_prop)).continuousOn
  | 2, i => (P.continuousOn i.1).comp cubeToDisc.continuous.continuousOn fun y hy => by
      rwa [mem_closedBall_zero_iff, norm_cubeToDisc, ← mem_closedBall_zero_iff]
  | _ + 3, e => e.elim

/-- The inverses of the characteristic maps are continuous on the open cells. -/
theorem continuousOn_carrierMap_symm [T2Space X] :
    ∀ n i, ContinuousOn (carrierMap P κ n i).symm (carrierMap P κ n i).target
  | 0, _ => continuousOn_const (c := (0 : Fin 0 → ℝ))
  | 1, s => continuousOn_symm_of_separated _ (isCompact_closedBall _ _) ball_subset_closedBall
      (continuousOn_carrierMap 1 s) fun _ hx _ hy h => edgeMap_eq s.1 hx hy h
  | 2, i => continuousOn_symm_of_separated _ (isCompact_closedBall _ _) ball_subset_closedBall
      (continuousOn_carrierMap 2 i) fun _ hx _ hy h => faceMap_eq i.1 hx hy h
  | _ + 3, e => e.elim

/-- The source of each characteristic map is the open cell. -/
theorem source_carrierMap : ∀ n i, (carrierMap P κ n i).source = ball 0 1
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | _ + 3, e => e.elim

/-- The open cells are disjoint. -/
theorem pairwiseDisjoint_carrierMap :
    (univ : Set (Σ n, carrierCell P κ n)).PairwiseDisjoint
      fun ni => carrierMap P κ ni.1 ni.2 '' ball 0 1 := by
  rintro ⟨n, i⟩ - ⟨m, j⟩ - hne
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, hzy⟩
  have hball : ∀ {y : Fin 2 → ℝ}, y ∈ ball (0 : Fin 2 → ℝ) 1 →
      cubeToDisc y ∈ ball (0 : ℂ) 1 := fun hy => by
    rwa [mem_ball_zero_iff, norm_cubeToDisc, ← mem_ball_zero_iff]
  match n, m, i, j, y, hy, z, hz, hzy with
  | 0, 0, v, w, _, _, _, _, h =>
    obtain rfl : v = w := Subtype.ext (h : w.1 = v.1).symm
    exact hne rfl
  | 0, 1, v, s, _, _, z, hz, h =>
    obtain ⟨r, -, hr⟩ := v.2
    exact P.point_notMem_vertexSet s.1 (edgeParam_mem_Ioo hz) ⟨r, hr.trans h.symm⟩
  | 1, 0, s, v, y, hy, _, _, h =>
    obtain ⟨r, -, hr⟩ := v.2
    exact P.point_notMem_vertexSet s.1 (edgeParam_mem_Ioo hy) ⟨r, hr.trans h⟩
  | 0, 2, v, i, _, _, z, hz, h =>
    obtain ⟨r, -, hr⟩ := v.2
    exact map_ne_point (hball hz) r 0 (h.trans hr.symm)
  | 2, 0, i, v, y, hy, _, _, h =>
    obtain ⟨r, -, hr⟩ := v.2
    exact map_ne_point (hball hy) r 0 (h.symm.trans hr.symm)
  | 1, 1, s, r, y, hy, z, hz, h =>
    rcases P.point_eq_point (edgeParam_mem_Ioo hy)
      (edgeParam_mem_Icc (ball_subset_closedBall hz)) h with ⟨h', -⟩ | ⟨h', -⟩
    · obtain rfl : r = s := Subtype.ext h'
      exact hne rfl
    · have h1 := s.2.2 (h' ▸ r.2.1)
      have h2 : (P.partner r.1).1 ∈ κ := by rw [h', P.partner_partner]; exact s.2.1
      have h3 := r.2.2 h2
      rw [h', P.partner_partner] at h3
      exact lt_asymm h1 h3
  | 1, 2, s, i, _, _, z, hz, h => exact map_ne_point (hball hz) _ _ h
  | 2, 1, i, s, y, hy, _, _, h => exact map_ne_point (hball hy) _ _ h.symm
  | 2, 2, i, j, y, hy, z, hz, h =>
    obtain rfl : j = i := Subtype.ext (P.interior_inj i.1 _ (hball hy) j.1 _
      (ball_subset_closedBall (hball hz)) h).1
    exact hne rfl
  | _ + 3, _, e, _, _, _, _, _, _ => exact e.elim
  | _, _ + 3, _, e, _, _, _, _, _ => exact e.elim

/-- The frontier of a cell lies in smaller cells. -/
theorem mapsTo_carrierMap : ∀ n i, MapsTo (carrierMap P κ n i) (sphere 0 1)
    (⋃ (m < n) (j : carrierCell P κ m), carrierMap P κ m j '' closedBall 0 1) := by
  have hcorner : ∀ s : P.Side, s.1 ∈ κ → ∀ (n : ℕ), 0 < n → P.point s 0 ∈
      ⋃ (m < n) (j : carrierCell P κ m), carrierMap P κ m j '' closedBall 0 1 :=
    fun s hs n hn => mem_iUnion₂.2 ⟨0, hn, mem_iUnion.2
      ⟨⟨P.point s 0, s, hs, rfl⟩, 0, mem_closedBall_self zero_le_one, rfl⟩⟩
  intro n i y hy
  match n, i with
  | 0, v =>
    rw [mem_sphere_zero_iff_norm, Subsingleton.elim y 0, norm_zero] at hy
    exact absurd hy zero_ne_one
  | 1, ⟨s, hs⟩ =>
    have h : |y 0| = 1 := by
      rw [mem_sphere_zero_iff_norm] at hy
      refine le_antisymm ?_ (hy ▸ ?_)
      · rw [← hy]; exact norm_le_pi_norm y 0
      · refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun j => ?_
        rw [Fin.fin_one_eq_zero j, Real.norm_eq_abs]
    change P.point s ((y 0 + 1) / 2) ∈ _
    rcases eq_or_eq_neg_of_abs_eq h with h | h <;> rw [h]
    · rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, P.point_one]
      exact hcorner (P.next s) hs.1 1 zero_lt_one
    · rw [show ((-1 : ℝ) + 1) / 2 = 0 by norm_num]
      exact hcorner s hs.1 1 zero_lt_one
  | 2, ⟨i, hi⟩ =>
    rw [mem_sphere_zero_iff_norm, ← norm_cubeToDisc] at hy
    have hn : P.sides i ≠ 0 := by have := P.two_le i; omega
    obtain ⟨T, hT, hT'⟩ := exists_rim_eq hn hy
    obtain ⟨e, he, v, hv, hev⟩ := exists_edgeSide
      (s := (⟨i, ⟨⌊T⌋₊, (Nat.floor_lt hT.1).2 hT.2⟩⟩ : P.Side)) hi (u := T - ⌊T⌋₊)
      ⟨by linarith [Nat.floor_le hT.1], by linarith [Nat.lt_floor_add_one T]⟩
    change P.map i (cubeToDisc y) ∈ _
    refine mem_iUnion₂.2 ⟨1, one_lt_two, mem_iUnion.2 ⟨⟨e, he⟩, fun _ => 2 * v - 1, ?_, ?_⟩⟩
    · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro _
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hv.1, hv.2]
    · change P.point e ((2 * v - 1 + 1) / 2) = _
      rw [show (2 * v - 1 + 1) / 2 = v by ring, hev, PolygonPresentation.point, ← hT']
      simp
  | _ + 3, e => exact e.elim

/-- The closed cells cover the union of the polygons. -/
theorem iUnion_carrierMap :
    ⋃ (n : ℕ) (j : carrierCell P κ n), carrierMap P κ n j '' closedBall 0 1 = carrier P κ := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨n, hx⟩ := mem_iUnion.1 hx
    obtain ⟨j, y, hy, rfl⟩ := mem_iUnion.1 hx
    match n, j with
    | 0, ⟨_, s, hs, rfl⟩ => exact ⟨s.1, hs, _, rim_mem_closedBall _ _, rfl⟩
    | 1, s => exact ⟨s.1.1, s.2.1, _, rim_mem_closedBall _ _, rfl⟩
    | 2, i =>
      exact ⟨i.1, i.2, cubeToDisc y, by
        rwa [mem_closedBall_zero_iff, norm_cubeToDisc, ← mem_closedBall_zero_iff], rfl⟩
    | _ + 3, e => exact e.elim
  · rintro _ ⟨i, hi, z, hz, rfl⟩
    refine mem_iUnion.2 ⟨2, mem_iUnion.2 ⟨⟨i, hi⟩, cubeToDisc.symm z, ?_, ?_⟩⟩
    · rwa [mem_closedBall_zero_iff, ← norm_cubeToDisc, cubeToDisc.apply_symm_apply,
        ← mem_closedBall_zero_iff]
    · exact congrArg (P.map i) (cubeToDisc.apply_symm_apply z)

/-- Twice the number of edges in a union of polygons is the number of its sides and of those on
its border. -/
theorem two_mul_ncard_edgeSides :
    2 * (edgeSides P κ).ncard = {s : P.Side | s.1 ∈ κ}.ncard +
      {s : P.Side | s.1 ∈ κ ∧ (P.partner s).1 ∉ κ}.ncard := by
  set f := Finite.equivFin P.Side
  set B := {s : P.Side | s.1 ∈ κ ∧ (P.partner s).1 ∉ κ}
  set E₁ := {s : P.Side | s.1 ∈ κ ∧ (P.partner s).1 ∈ κ ∧ f s < f (P.partner s)}
  have hE : edgeSides P κ = E₁ ∪ B := by
    ext s
    simp only [edgeSides, E₁, B, mem_ofPred_eq, mem_union]
    tauto
  have hS : {s : P.Side | s.1 ∈ κ} = E₁ ∪ P.partner '' E₁ ∪ B := by
    ext s
    constructor
    · intro hs
      by_cases hp : (P.partner s).1 ∈ κ
      · rcases lt_trichotomy (f s) (f (P.partner s)) with h | h | h
        · exact Or.inl (Or.inl ⟨hs, hp, h⟩)
        · exact absurd (f.injective h) (P.partner_ne s).symm
        · refine Or.inl (Or.inr ⟨P.partner s, ⟨hp, ?_, ?_⟩, P.partner_partner s⟩)
          · rwa [P.partner_partner]
          · rwa [P.partner_partner]
      · exact Or.inr ⟨hs, hp⟩
    · rintro ((h | ⟨r, hr, rfl⟩) | h)
      exacts [h.1, hr.2.1, h.1]
  have h1 : Disjoint E₁ (P.partner '' E₁) := Set.disjoint_left.2 fun s hs ⟨r, hr, hrs⟩ => by
    subst hrs
    have h := hs.2.2
    rw [P.partner_partner] at h
    exact lt_asymm h hr.2.2
  have h2 : Disjoint (E₁ ∪ P.partner '' E₁) B := Set.disjoint_left.2 fun s hs hB => by
    rcases hs with h | ⟨r, hr, rfl⟩
    · exact hB.2 h.2.1
    · exact hB.2 (by rw [P.partner_partner]; exact hr.1)
  rw [hE, hS, ncard_union_eq (h2.mono_left subset_union_left), ncard_union_eq h2,
    ncard_union_eq h1,
    ncard_image_of_injective _ (Function.Involutive.injective P.partner_partner)]
  ring

/-- **The Euler characteristic of a union of polygons.**  Twice it is twice the number of the
images of corners, less the number of sides and of sides on the border, plus twice the number
of polygons. -/
theorem two_mul_eulerCharacteristic_carrier [T2Space X] (κ : Set ι) :
    2 * eulerCharacteristic (carrier P κ) = 2 * ((cornerSet P κ).ncard : ℤ) -
      {s : P.Side | s.1 ∈ κ}.ncard - {s : P.Side | s.1 ∈ κ ∧ (P.partner s).1 ∉ κ}.ncard +
        2 * κ.ncard := by
  have hev : ∀ᶠ n in Filter.atTop, IsEmpty (carrierCell P κ n) :=
    Filter.eventually_atTop.2 ⟨3, fun n hn => by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      exact inferInstanceAs (IsEmpty Empty)⟩
  have hfin : ∀ n, _root_.Finite (carrierCell P κ n)
    | 0 => (show (cornerSet P κ).Finite from (finite_range fun s : P.Side => P.point s 0).subset
        fun _ ⟨s, _, h⟩ => ⟨s, h⟩).to_subtype
    | 1 => inferInstanceAs (_root_.Finite (edgeSides P κ))
    | 2 => inferInstanceAs (_root_.Finite κ)
    | _ + 3 => inferInstanceAs (_root_.Finite Empty)
  let := CWComplex.mkFinite (carrier P κ) (carrierCell P κ) (carrierMap P κ) hev hfin
    source_carrierMap continuousOn_carrierMap continuousOn_carrierMap_symm
    pairwiseDisjoint_carrierMap mapsTo_carrierMap iUnion_carrierMap
  have : RelCWComplex.Finite (carrier P κ) := CWComplex.finite_mkFinite (carrier P κ)
    (carrierCell P κ) (carrierMap P κ) hev hfin
    source_carrierMap continuousOn_carrierMap continuousOn_carrierMap_symm
    pairwiseDisjoint_carrierMap mapsTo_carrierMap iUnion_carrierMap
  rw [eulerCharacteristic_eq_finsum_finrank,
    Topology.CWComplex.finsum_finrank_singularHomology (carrier P κ)]
  change 2 * (∑ᶠ n : ℕ, (-1 : ℤ) ^ n * (Nat.card (carrierCell P κ n) : ℤ)) = _
  rw [finsum_eq_sum_of_support_subset (s := Finset.range 3) _ (fun n hn => by
    simp only [Finset.coe_range, mem_Iio]
    by_contra h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 h)
    exact hn (by simp [carrierCell]))]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, carrierCell,
    Nat.card_coe_set_eq]
  have h := two_mul_ncard_edgeSides (P := P) (κ := κ)
  omega

end NormalSurfaces
