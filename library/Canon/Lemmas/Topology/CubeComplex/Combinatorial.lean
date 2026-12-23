import Canon.Topology.CATZeroCubeComplex
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Maps.Basic
import Mathlib.Tactic.NormNum

/-!
# Cells, combinatorial maps and cubical actions

* A cube meets finitely many open cubes and each point has finitely many preimages in a cube; so
  a set of points with at most one in each open cube is closed, and a compact set meets finitely
  many open cubes.
* Combinatorial maps are continuous and compose, and the inverse of a bijective one is
  combinatorial.
* A cubical action is by homeomorphisms. It is properly discontinuous exactly when the point
  stabilisers are finite, and cocompact exactly when it has finitely many orbits of cubes.
* A free cubical action has a quotient complex, and two quotient complexes differ by reindexing
  and isometries of the cubes.
-/

noncomputable section

universe u v w

namespace CubeComplex

/-- The centre of the cube `[0,1]ⁿ`. -/
def midpoint (n : ℕ) : Cube n :=
  fun _ => ⟨1 / 2, by norm_num, by norm_num⟩

/-- The centre is interior. -/
theorem isInterior_midpoint (n : ℕ) : IsInterior (midpoint n) :=
  fun _ => by constructor <;> norm_num [midpoint]

namespace CubeIsometry

variable {n : ℕ}

/-- The identity of the cube. -/
protected def id (n : ℕ) : CubeIsometry n :=
  ⟨1, fun _ => false⟩

/-- The identity fixes every point. -/
@[simp]
theorem id_apply (x : Cube n) : (CubeIsometry.id n).apply x = x :=
  funext fun _ => by simp [CubeIsometry.id, apply]

/-- The composite `σ ∘ τ` of two isometries of the cube. -/
def comp (σ τ : CubeIsometry n) : CubeIsometry n :=
  ⟨σ.perm.trans τ.perm, fun i => xor (σ.flip i) (τ.flip (σ.perm i))⟩

/-- The action of a composite. -/
theorem comp_apply (σ τ : CubeIsometry n) (x : Cube n) :
    (σ.comp τ).apply x = σ.apply (τ.apply x) := funext fun i => by
  simp only [comp, apply, Equiv.trans_apply]
  rcases Bool.eq_false_or_eq_true (σ.flip i) with h | h <;>
    rcases Bool.eq_false_or_eq_true (τ.flip (σ.perm i)) with h' | h' <;> simp [h, h']

/-- The inverse isometry of the cube. -/
def symm (σ : CubeIsometry n) : CubeIsometry n :=
  ⟨σ.perm.symm, fun i => σ.flip (σ.perm.symm i)⟩

/-- The inverse undoes the isometry. -/
@[simp]
theorem symm_apply (σ : CubeIsometry n) (x : Cube n) : σ.symm.apply (σ.apply x) = x :=
  funext fun i => by cases h : σ.flip (σ.perm.symm i) <;> simp [symm, apply, h]

/-- The isometry undoes its inverse. -/
@[simp]
theorem apply_symm (σ : CubeIsometry n) (x : Cube n) : σ.apply (σ.symm.apply x) = x :=
  funext fun i => by cases h : σ.flip i <;> simp [symm, apply, h]

/-- An isometry of the cube is continuous. -/
theorem continuous_apply (σ : CubeIsometry n) : Continuous σ.apply := by
  refine continuous_pi fun i => ?_
  simp only [apply]
  cases σ.flip i
  · simpa using _root_.continuous_apply (σ.perm i)
  · simpa [Function.comp_def] using
      unitInterval.continuous_symm.comp (_root_.continuous_apply (σ.perm i))

/-- An isometry keeps interior points interior. -/
theorem isInterior_apply (σ : CubeIsometry n) {x : Cube n} (hx : IsInterior x) :
    IsInterior (σ.apply x) := fun i => by
  have := hx (σ.perm i)
  cases h : σ.flip i <;> simp [apply, h, unitInterval.coe_symm_eq, this.1, this.2]

/-- An isometry fixes the centre. -/
@[simp]
theorem apply_midpoint (σ : CubeIsometry n) : σ.apply (midpoint n) = midpoint n :=
  funext fun i => by
    cases h : σ.flip i <;> simp [apply, h, midpoint, Subtype.ext_iff]
    norm_num

end CubeIsometry

variable {X : Type u} [TopologicalSpace X] (K : CubeComplex X)

/-- Interior points with one image are one point of one cube. -/
theorem eq_of_interior_eq {n m : ℕ} {e : K.cell n} {f : K.cell m} {x : Cube n} {y : Cube m}
    (hx : IsInterior x) (hy : IsInterior y) (h : K.map e x = K.map f y) :
    (⟨n, e, x⟩ : Σ k, K.cell k × Cube k) = ⟨m, f, y⟩ := by
  obtain ⟨p, -, hp⟩ := K.existsUnique_interior (K.map f y)
  exact (hp ⟨n, e, x⟩ ⟨hx, h⟩).trans (hp ⟨m, f, y⟩ ⟨hy, rfl⟩).symm

/-- The centre of a cube of the complex. -/
def cubeCentre (p : Σ n, K.cell n) : X :=
  K.map p.2 (midpoint p.1)

/-- A cube is determined by its centre. -/
theorem cubeCentre_injective : Function.Injective K.cubeCentre := by
  rintro ⟨n, e⟩ ⟨m, f⟩ h
  have := congrArg (fun p : Σ k, K.cell k × Cube k => (⟨p.1, p.2.1⟩ : Σ k, K.cell k))
    (K.eq_of_interior_eq (isInterior_midpoint n) (isInterior_midpoint m) h)
  exact this

/-- A point of the cube that is not interior lies in a face. -/
theorem exists_faceInclusion_eq {n : ℕ} {x : Cube (n + 1)} (hx : ¬IsInterior x) :
    ∃ (i : Fin (n + 1)) (b : Bool) (y : Cube n), faceInclusion i b y = x := by
  simp only [IsInterior, not_forall] at hx
  obtain ⟨i, hi⟩ := hx
  have hb : ∃ b, x i = endPoint b := by
    by_cases h0 : x i = 0
    · exact ⟨false, by simp [endPoint, h0]⟩
    by_cases h1 : x i = 1
    · exact ⟨true, by simp [endPoint, h1]⟩
    exact absurd ⟨unitInterval.pos_iff_ne_zero.2 h0, unitInterval.lt_one_iff_ne_one.2 h1⟩ hi
  obtain ⟨b, hb⟩ := hb
  exact ⟨i, b, i.removeNth x, by rw [faceInclusion, ← hb, Fin.insertNth_self_removeNth]⟩

/-- A cube meets finitely many open cubes. -/
theorem exists_finite_cells_hit : ∀ {n : ℕ} (e : K.cell n),
    ∃ s : Set (Σ k, K.cell k), s.Finite ∧
      ∀ x, ∃ p ∈ s, ∃ y, IsInterior y ∧ K.map p.2 y = K.map e x
  | 0, e => ⟨{⟨0, e⟩}, Set.finite_singleton _, fun x =>
      ⟨⟨0, e⟩, rfl, x, fun i => i.elim0, rfl⟩⟩
  | n + 1, e => by
    choose f σ hf using K.exists_face e
    choose s hs hcover using fun p : Fin (n + 1) × Bool => exists_finite_cells_hit (f p.1 p.2)
    refine ⟨insert ⟨n + 1, e⟩ (⋃ p, s p), (Set.finite_iUnion hs).insert _, fun x => ?_⟩
    by_cases hx : IsInterior x
    · exact ⟨⟨n + 1, e⟩, Set.mem_insert _ _, x, hx, rfl⟩
    obtain ⟨i, b, z, rfl⟩ := exists_faceInclusion_eq hx
    obtain ⟨p, hp, y, hy, hyz⟩ := hcover (i, b) ((σ i b).apply z)
    exact ⟨p, Set.mem_insert_of_mem _ (Set.mem_iUnion.2 ⟨(i, b), hp⟩), y, hy,
      hyz.trans (hf i b z).symm⟩

/-- A point has finitely many preimages in each cube. -/
theorem finite_preimage_singleton : ∀ {n : ℕ} (e : K.cell n) (p : X),
    (K.map e ⁻¹' {p}).Finite
  | 0, e, p => Set.toFinite _
  | n + 1, e, p => by
    choose f σ hf using K.exists_face e
    have hint : {x | IsInterior x ∧ K.map e x = p}.Subsingleton := fun x hx y hy => by
      simpa using K.eq_of_interior_eq hx.1 hy.1 (hx.2.trans hy.2.symm)
    have hfaces : (⋃ q : Fin (n + 1) × Bool, faceInclusion q.1 q.2 ''
        ((σ q.1 q.2).apply ⁻¹' (K.map (f q.1 q.2) ⁻¹' {p}))).Finite :=
      Set.finite_iUnion fun q => ((finite_preimage_singleton _ p).preimage
        (fun _ _ _ _ h => by simpa using congrArg (σ q.1 q.2).symm.apply h)).image _
    refine (hint.finite.union hfaces).subset fun x hx => ?_
    by_cases h : IsInterior x
    · exact Or.inl ⟨h, hx⟩
    obtain ⟨i, b, z, rfl⟩ := exists_faceInclusion_eq h
    exact Or.inr (Set.mem_iUnion.2 ⟨(i, b), z, by simpa [hf i b z] using hx, rfl⟩)

/-- The cube whose open cube contains a point. -/
def openCell (x : X) : Σ n, K.cell n :=
  ⟨(K.existsUnique_interior x).choose.1, (K.existsUnique_interior x).choose.2.1⟩

/-- The open cube of an interior point of a cube is that cube. -/
theorem openCell_map {n : ℕ} (e : K.cell n) {y : Cube n} (hy : IsInterior y) :
    K.openCell (K.map e y) = ⟨n, e⟩ := by
  have := (K.existsUnique_interior (K.map e y)).choose_spec.2 ⟨n, e, y⟩ ⟨hy, rfl⟩
  rw [openCell, ← this]

/-- A point is an interior point of its open cube. -/
theorem exists_openCell (x : X) :
    ∃ y, IsInterior y ∧ K.map (K.openCell x).2 y = x :=
  ⟨_, (K.existsUnique_interior x).choose_spec.1⟩

/-- Every point is an interior point of some cube. -/
theorem exists_interior (x : X) : ∃ (n : ℕ) (e : K.cell n) (y : Cube n),
    IsInterior y ∧ K.map e y = x :=
  ⟨_, _, K.exists_openCell x⟩

/-- The open cube of a centre. -/
theorem openCell_cubeCentre (p : Σ n, K.cell n) : K.openCell (K.cubeCentre p) = p :=
  K.openCell_map p.2 (isInterior_midpoint p.1)

/-- A set with at most one point in each open cube is closed. -/
theorem isClosed_of_injOn {s : Set X} (hs : s.InjOn K.openCell) : IsClosed s := by
  refine K.isClosed_of_preimage s fun n e => ?_
  obtain ⟨t, ht, hcover⟩ := K.exists_finite_cells_hit e
  have hfin : (s ∩ Set.range (K.map e)).Finite := by
    refine Set.Finite.of_finite_image (ht.subset ?_) (hs.mono Set.inter_subset_left)
    rintro _ ⟨_, ⟨-, x, rfl⟩, rfl⟩
    obtain ⟨p, hp, y, hy, hyx⟩ := hcover x
    rwa [← hyx, K.openCell_map p.2 hy]
  rw [← Set.preimage_inter_range, ← Set.biUnion_of_singleton (s ∩ Set.range (K.map e)),
    Set.preimage_iUnion₂]
  exact (hfin.biUnion fun p _ => K.finite_preimage_singleton e p).isClosed

/-- A compact set meets finitely many open cubes. -/
theorem finite_openCell_image {C : Set X} (hC : IsCompact C) : (K.openCell '' C).Finite := by
  choose r hrC hr using fun (p : K.openCell '' C) => p.2
  set D := Set.range r with hD
  have hinj : D.InjOn K.openCell := by
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ h
    rw [hr p, hr q] at h
    rw [Subtype.ext h]
  have hcpt : IsCompact D := by
    refine hC.of_isClosed_subset (K.isClosed_of_injOn hinj) ?_
    rintro _ ⟨p, rfl⟩
    exact hrC p
  have : DiscreteTopology D := discreteTopology_iff_forall_isClosed.2 fun t => by
    rw [← Set.preimage_image_eq t Subtype.val_injective]
    exact (K.isClosed_of_injOn (hinj.mono (Subtype.coe_image_subset _ _))).preimage
      continuous_subtype_val
  have hDfin : D.Finite := hcpt.finite (isDiscrete_iff_discreteTopology.2 this)
  exact (hDfin.image K.openCell).subset fun p hp => ⟨r ⟨p, hp⟩, ⟨_, rfl⟩, hr ⟨p, hp⟩⟩

variable {Y : Type v} [TopologicalSpace Y] {L : CubeComplex Y}

/-- The identity is combinatorial. -/
theorem isCombinatorialMap_id : K.IsCombinatorialMap K id :=
  fun n e => ⟨e, CubeIsometry.id n, fun x => by simp⟩

variable {K}

/-- A combinatorial map is continuous. -/
theorem IsCombinatorialMap.continuous {f : X → Y} (hf : K.IsCombinatorialMap L f) :
    Continuous f := by
  refine continuous_iff_isClosed.2 fun s hs => K.isClosed_of_preimage _ fun n e => ?_
  obtain ⟨e', σ, h⟩ := hf n e
  have : K.map e ⁻¹' (f ⁻¹' s) = σ.apply ⁻¹' (L.map e' ⁻¹' s) := Set.ext fun x => by simp [h x]
  rw [this]
  exact (hs.preimage (L.map e').continuous).preimage σ.continuous_apply

/-- Combinatorial maps compose. -/
theorem IsCombinatorialMap.comp {Z : Type w} [TopologicalSpace Z] {M : CubeComplex Z}
    {f : X → Y} {g : Y → Z} (hg : L.IsCombinatorialMap M g) (hf : K.IsCombinatorialMap L f) :
    K.IsCombinatorialMap M (g ∘ f) := fun n e => by
  obtain ⟨e', σ, h⟩ := hf n e
  obtain ⟨e'', τ, h'⟩ := hg n e'
  exact ⟨e'', τ.comp σ, fun x => by simp [h x, h' (σ.apply x), CubeIsometry.comp_apply]⟩

/-- A combinatorial map carries open cubes into open cubes of the same dimension. -/
theorem IsCombinatorialMap.openCell_apply {f : X → Y} (hf : K.IsCombinatorialMap L f) (x : X) :
    f (K.cubeCentre (K.openCell x)) = L.cubeCentre (L.openCell (f x)) := by
  obtain ⟨n, e, y, hy, rfl⟩ := K.exists_interior x
  obtain ⟨e', σ, h⟩ := hf n e
  rw [K.openCell_map e hy, h y, L.openCell_map e' (σ.isInterior_apply hy)]
  simp [cubeCentre, h]

/-- Every cube of the target of a surjective combinatorial map is the image of a cube, and the
inverse relation is again by an isometry of the cube. -/
theorem IsCombinatorialMap.exists_lift {f : X → Y} (hf : K.IsCombinatorialMap L f)
    (hsurj : Function.Surjective f) {n : ℕ} (e' : L.cell n) :
    ∃ (e : K.cell n) (σ : CubeIsometry n), ∀ x, f (K.map e (σ.apply x)) = L.map e' x := by
  obtain ⟨x, hx⟩ := hsurj (L.map e' (midpoint n))
  obtain ⟨⟨m, e, y⟩, ⟨hy, hyx⟩, -⟩ := K.existsUnique_interior x
  obtain ⟨e'', σ, h⟩ := hf m e
  have hz := L.eq_of_interior_eq (σ.isInterior_apply hy) (isInterior_midpoint n)
    (by rw [← h y, hyx, hx])
  obtain rfl : m = n := congrArg Sigma.fst hz
  obtain rfl : e'' = e' := congrArg Prod.fst (eq_of_heq (Sigma.mk.injEq .. ▸ hz).2)
  exact ⟨e, σ.symm, fun x => by simp [h]⟩

/-- The inverse of a bijective combinatorial map is combinatorial. -/
theorem IsCombinatorialMap.of_leftInverse {f : X → Y} {g : Y → X}
    (hf : K.IsCombinatorialMap L f) (hgf : Function.LeftInverse g f)
    (hfg : Function.RightInverse g f) : L.IsCombinatorialMap K g := fun n e' => by
  obtain ⟨e, σ, h⟩ := hf.exists_lift hfg.surjective e'
  exact ⟨e, σ, fun x => by rw [← h x, hgf]⟩

variable {G : Type w} [Group G] [MulAction G X]

/-- A cubical action is by homeomorphisms. -/
theorem IsCubicalAction.continuousConstSMul (h : K.IsCubicalAction G) :
    ContinuousConstSMul G X :=
  ⟨fun g => (h g).continuous⟩

/-- An element of a cubical action moves the centre of an open cube to a centre. -/
theorem IsCubicalAction.smul_cubeCentre (h : K.IsCubicalAction G) (g : G) (x : X) :
    g • K.cubeCentre (K.openCell x) = K.cubeCentre (K.openCell (g • x)) :=
  (h g).openCell_apply x

/-- A cubical action is properly discontinuous exactly when the point stabilisers are finite. -/
theorem IsCubicalAction.properlyDiscontinuousSMul_iff (h : K.IsCubicalAction G) :
    ProperlyDiscontinuousSMul G X ↔ ∀ x : X, {g : G | g • x = x}.Finite := by
  refine ⟨fun _ x => ProperlyDiscontinuousSMul.finite_stabilizer' G x, fun hfin => ⟨?_⟩⟩
  intro A B hA hB
  have hcoset : ∀ p q : Σ n, K.cell n,
      {g : G | g • K.cubeCentre p = K.cubeCentre q}.Finite := by
    intro p q
    by_cases hne : ∃ g₀ : G, g₀ • K.cubeCentre p = K.cubeCentre q
    · obtain ⟨g₀, hg₀⟩ := hne
      refine ((hfin (K.cubeCentre p)).image (g₀ * ·)).subset fun g hg => ⟨g₀⁻¹ * g, ?_, by simp⟩
      simp only [Set.mem_ofPred_eq, mul_smul] at hg ⊢
      rw [hg, ← hg₀, inv_smul_smul]
    · exact Set.finite_empty.subset fun g hg => hne ⟨g, hg⟩
  refine (((K.finite_openCell_image hA).biUnion fun p _ =>
    (K.finite_openCell_image hB).biUnion fun q _ => hcoset p q)).subset ?_
  rintro g ⟨_, ⟨a, ha, rfl⟩, hb⟩
  simp only [Set.mem_iUnion]
  exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨g • a, hb, rfl⟩, h.smul_cubeCentre g a⟩

/-- The orbit space is compact exactly when there are finitely many orbits of cubes. -/
theorem IsCubicalAction.compactSpace_iff (h : K.IsCubicalAction G) :
    CompactSpace (MulAction.orbitRel.Quotient G X) ↔
      ∃ s : Set (Σ n, K.cell n), s.Finite ∧
        ∀ p, ∃ q ∈ s, ∃ g : G, g • K.cubeCentre q = K.cubeCentre p := by
  constructor
  · intro _
    let π : X → MulAction.orbitRel.Quotient G X := Quotient.mk _
    set D := π '' Set.range K.cubeCentre with hD
    have hclosed : ∀ t ⊆ D, IsClosed t := fun t ht => by
      refine (isQuotientMap_quotient_mk'.isClosed_preimage).1
        (K.isClosed_of_injOn fun x hx y hy hxy => ?_)
      have hrange : ∀ z : X, π z ∈ D → K.cubeCentre (K.openCell z) = z := by
        rintro z ⟨_, ⟨p, rfl⟩, hp⟩
        obtain ⟨g, hg⟩ := Quotient.exact hp
        have hz : g⁻¹ • K.cubeCentre p = z := by rw [← hg, inv_smul_smul]
        rw [← hz, ← h.smul_cubeCentre, K.openCell_cubeCentre]
      rw [← hrange x (ht hx), ← hrange y (ht hy), hxy]
    have : DiscreteTopology D := discreteTopology_iff_forall_isClosed.2 fun t => by
      rw [← Set.preimage_image_eq t Subtype.val_injective]
      exact (hclosed _ (Subtype.coe_image_subset _ _)).preimage continuous_subtype_val
    have hDfin : D.Finite :=
      ((hclosed D subset_rfl).isCompact).finite (isDiscrete_iff_discreteTopology.2 this)
    choose r hr using fun z : D => (show ∃ p, π (K.cubeCentre p) = z by
      obtain ⟨_, ⟨p, rfl⟩, hp⟩ := z.2
      exact ⟨p, hp⟩)
    have := hDfin.to_subtype
    refine ⟨Set.range r, Set.finite_range r, fun p => ?_⟩
    have hp : π (K.cubeCentre p) ∈ D := ⟨_, ⟨p, rfl⟩, rfl⟩
    obtain ⟨g, hg⟩ := Quotient.exact (hr ⟨_, hp⟩)
    refine ⟨r ⟨_, hp⟩, ⟨_, rfl⟩, g⁻¹, ?_⟩
    rw [← hg, inv_smul_smul]
  · rintro ⟨s, hs, hall⟩
    refine ⟨?_⟩
    have huniv : (⋃ q ∈ s, Quotient.mk _ '' Set.range (K.map q.2)) =
        (Set.univ : Set (MulAction.orbitRel.Quotient G X)) := by
      refine Set.eq_univ_of_forall fun z => ?_
      obtain ⟨x, rfl⟩ := Quotient.mk_surjective z
      obtain ⟨q, hq, g, hg⟩ := hall (K.openCell x)
      have hgi : g⁻¹ • K.cubeCentre (K.openCell x) = K.cubeCentre q := by
        rw [← hg, inv_smul_smul]
      rw [h.smul_cubeCentre] at hgi
      obtain ⟨n, e, w, hwi, hw⟩ := K.exists_interior (g⁻¹ • x)
      rw [← hw, K.openCell_map e hwi] at hgi
      obtain rfl := K.cubeCentre_injective hgi
      simp only [Set.mem_iUnion]
      exact ⟨_, hq, g⁻¹ • x, ⟨w, hw⟩, Quotient.sound ⟨g⁻¹, rfl⟩⟩
    rw [← huniv]
    exact hs.isCompact_biUnion fun q _ =>
      (isCompact_range (K.map q.2).continuous).image continuous_quot_mk

/-- A free cubical action has a quotient complex. -/
theorem IsCubicalAction.exists_isQuotientComplex (h : K.IsCubicalAction G) [IsCancelSMul G X] :
    ∃ L, K.IsQuotientComplex G L := by
  let r : ∀ n, Setoid (K.cell n) := fun n =>
    (MulAction.orbitRel G X).comap fun e => K.cubeCentre ⟨n, e⟩
  let π : X → MulAction.orbitRel.Quotient G X := Quotient.mk _
  have hmove : ∀ (n : ℕ) (e : K.cell n),
      ∃ σ : CubeIsometry n, ∀ x, π (K.map e x) =
        π (K.map (Quotient.mk (r n) e).out (σ.apply x)) := by
    intro n e
    obtain ⟨g, hg⟩ := (Quotient.mk_out (s := r n) e : _ ∈ MulAction.orbit G _)
    obtain ⟨e', σ, hσ⟩ := h g n e
    have he : (⟨n, e'⟩ : Σ k, K.cell k) = ⟨n, (Quotient.mk (r n) e).out⟩ := by
      refine K.cubeCentre_injective (Eq.trans ?_ hg)
      simp [cubeCentre, hσ]
    obtain rfl : e' = (Quotient.mk (r n) e).out := eq_of_heq (Sigma.mk.injEq .. ▸ he).2
    exact ⟨σ, fun x => Quotient.sound ⟨g⁻¹, by simp [← hσ x]⟩⟩
  let L : CubeComplex (MulAction.orbitRel.Quotient G X) :=
    { cell := fun n => Quotient (r n)
      map := fun {n} c => ⟨fun x => π (K.map c.out x),
        continuous_quot_mk.comp (K.map c.out).continuous⟩
      exists_face := fun {n} c i b => by
        obtain ⟨e', σ, hσ⟩ := K.exists_face c.out i b
        obtain ⟨τ, hτ⟩ := hmove n e'
        refine ⟨Quotient.mk (r n) e', τ.comp σ, fun x => ?_⟩
        change π (K.map c.out _) = π (K.map _ _)
        rw [hσ x, hτ (σ.apply x), CubeIsometry.comp_apply]
      existsUnique_interior := fun z => by
        obtain ⟨x, rfl⟩ := Quotient.mk_surjective z
        obtain ⟨⟨n, e, y⟩, ⟨hy, hyx⟩, -⟩ := K.existsUnique_interior x
        obtain ⟨τ, hτ⟩ := hmove n e
        refine ⟨⟨n, Quotient.mk (r n) e, τ.apply y⟩,
          ⟨τ.isInterior_apply hy, (hτ y).symm.trans (congrArg π hyx)⟩, ?_⟩
        rintro ⟨m, c, w⟩ ⟨hw, hwx⟩
        obtain ⟨g, hg⟩ := Quotient.exact (hwx.trans ((congrArg π hyx).symm.trans (hτ y)))
        obtain ⟨e'', σ', hσ'⟩ := h g n (Quotient.mk (r n) e).out
        have hz := K.eq_of_interior_eq (σ'.isInterior_apply (τ.isInterior_apply hy)) hw
          ((hσ' (τ.apply y)).symm.trans hg)
        obtain rfl : n = m := congrArg Sigma.fst hz
        obtain ⟨h₁, h₂⟩ : e'' = c.out ∧ σ'.apply (τ.apply y) = w :=
          Prod.mk.injEq .. ▸ eq_of_heq (Sigma.mk.injEq .. ▸ hz).2
        have hcentre : g • K.cubeCentre ⟨n, (Quotient.mk (r n) e).out⟩ =
            K.cubeCentre ⟨n, c.out⟩ := by simp [cubeCentre, hσ', h₁]
        have hc : c = Quotient.mk (r n) e := by
          rw [← c.out_eq, ← (Quotient.mk (r n) e).out_eq]
          exact Quotient.sound ⟨g, hcentre⟩
        subst hc
        simp only [IsCancelSMul.eq_one_of_smul hcentre, one_smul] at hg
        have hw' := (Prod.mk.injEq .. ▸ eq_of_heq (Sigma.mk.injEq .. ▸
          K.eq_of_interior_eq (τ.isInterior_apply hy) hw hg).2 : _ ∧ _).2
        rw [hw']
      isClosed_of_preimage := fun s hs => by
        refine isQuotientMap_quotient_mk'.isClosed_preimage.1
          (K.isClosed_of_preimage _ fun n e => ?_)
        obtain ⟨τ, hτ⟩ := hmove n e
        have hc := (hs n (Quotient.mk (r n) e)).preimage τ.continuous_apply
        convert hc using 1
        ext x
        exact iff_of_eq (congrArg (· ∈ s) (hτ x))
      finiteDimensional := by
        obtain ⟨N, hN⟩ := K.finiteDimensional
        exact ⟨N, fun n hn => ⟨fun c => (hN n hn).false c.out⟩⟩ }
  refine ⟨L, fun n e => ?_⟩
  obtain ⟨τ, hτ⟩ := hmove n e
  exact ⟨Quotient.mk (r n) e, τ, hτ⟩

/-- Two quotient complexes differ by reindexing and isometries of the cubes. -/
theorem IsQuotientComplex.isCombinatorialMap_id
    {L L' : CubeComplex (MulAction.orbitRel.Quotient G X)} (hL : K.IsQuotientComplex G L)
    (hL' : K.IsQuotientComplex G L') : L.IsCombinatorialMap L' id := fun n c => by
  obtain ⟨e, σ, he⟩ := hL.exists_lift Quotient.mk_surjective c
  obtain ⟨c', τ, hc'⟩ := hL' n e
  exact ⟨c', τ.comp σ, fun x => by simp [← he x, hc', CubeIsometry.comp_apply]⟩

end CubeComplex

end
