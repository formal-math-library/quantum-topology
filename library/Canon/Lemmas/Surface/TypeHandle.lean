/-
The union of a surface of finite type and a pair of pants along two circles: a handle.
-/
import Canon.Lemmas.Surface.TypeNormalForm
import Canon.Lemmas.Surface.StandardHandle

/-!
# Union of a typed surface and a pair of pants along two circles

Gluing a pair of pants to a connected surface along two of its boundary circles adds a handle
and gives an orientable surface of genus one more - or a non-orientable one, according to how
the circles are identified.  The type `Surface.IsOfType` carries no orientation; the two cases
are told apart by the degrees of maps to the circle:

* `Surface.IsOfType.union_of_inter_eq_two_circles`: let `A` of type `(g, n + 2, 0)` and `B` of
  type `(0, 3, 0)` be subsets of a Hausdorff space which meet in two disjoint embedded circles of
  non-planar points of both, parametrised by `a₁ = b₁` and `a₂ = b₂`.  Suppose that on `A`, and
  on `B`, every map to the circle which has degree zero along the other boundary circles has
  opposite degrees along the two circles.  Then `A ∪ B` has type `(g + 1, n + 1, 0)`.

For a compact oriented surface with its boundary circles parametrised compatibly with the
boundary orientation the hypothesis holds: the degrees of a map to the circle along the boundary
circles add up to zero.

## Steps of the proof

* `Surface.IsOfType.exists_homeomorph_compl_pair`: the normal form
  (`Surface.IsOfType.exists_homeomorph_compl_discs_of_circles`) maps the surface onto the
  complement of discs in the standard surface, the two circles going to the boundary circles of
  two prescribed discs up to signs `ε₁`, `ε₂`.
* `Surface.IsOfType.exists_homeomorph_compl_coherentPair`: if the two discs form a coherent pair,
  its circle-valued map pulls back to a map with degrees `ε₁`, `ε₂` along the two circles and
  degree zero along the other boundary loops (`Surface.degree_eq_zero_of_not_isPlanarAt`), so
  `ε₁ + ε₂ = 0`, and the reflection of the pair makes `ε₁ = 1`.
* `Surface.exists_embedding_of_handle_side`: each side of the handle decomposition
  `Surface.exists_handle_standard` of the standard surface of genus `g + 1` receives its surface
  by an embedding, and the spare discs become discs of the standard surface of genus `g + 1`.
* `Surface.exists_homeomorph_union_of_agree`: the two embeddings agree on both circles and paste
  to a homeomorphism onto the standard surface of genus `g + 1` with discs removed.
-/

open Set Metric Topology Function

namespace Circle

/-- A loop in the image of the closed unit disc under an embedding of the plane, followed by a
circle-valued map that is continuous on that image, has degree zero: the loop contracts along
the radii of the disc. -/
theorem degree_eq_zero_of_forall_mem_image_closedBall {M : Type*} [TopologicalSpace M]
    {F : EuclideanSpace ℝ (Fin 2) → M} (hF : IsEmbedding F) {u : M → Circle}
    (hu : ContinuousOn u (F '' closedBall 0 1)) {c : Circle → M} (hc : Continuous c)
    (hmem : ∀ z, c z ∈ F '' closedBall 0 1) (h : Continuous fun z => u (c z)) :
    Circle.degree ⟨fun z => u (c z), h⟩ = 0 := by
  rw [degree_eq_zero_iff_nullhomotopic]
  choose w hw hwc using hmem
  have hwcont : Continuous w := by
    rw [hF.continuous_iff]
    exact hc.congr fun z => (hwc z).symm
  have hmem' : ∀ p : unitInterval × Circle, F ((p.1 : ℝ) • w p.2) ∈ F '' closedBall 0 1 := by
    intro p
    refine mem_image_of_mem _ ?_
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg p.1.2.1]
    have h1 := mem_closedBall_zero_iff.1 (hw p.2)
    have h2 := p.1.2.2
    have h3 := norm_nonneg (w p.2)
    nlinarith [p.1.2.1]
  have hcont : Continuous fun p : unitInterval × Circle => u (F ((p.1 : ℝ) • w p.2)) := by
    refine hu.comp_continuous (hF.continuous.comp ?_) hmem'
    exact (continuous_subtype_val.comp continuous_fst).smul (hwcont.comp continuous_snd)
  refine ⟨u (F 0), ContinuousMap.Homotopic.symm ⟨⟨⟨fun p => u (F ((p.1 : ℝ) • w p.2)), hcont⟩,
    fun z => ?_, fun z => ?_⟩⟩⟩
  · simp
  · simp [hwc]

end Circle

namespace Surface

/-! ### The reflection of the plane -/

/-- The reflection of the plane carries the point `z` of the unit circle to `z⁻¹`. -/
theorem planeConj_circlePlane (z : Circle) : planeConj (circlePlane z) = circlePlane z⁻¹ := by
  ext i
  fin_cases i <;> simp [planeConj, circlePlane]

/-- The reflection of the plane maps the open unit disc onto itself. -/
theorem planeConj_image_ball : planeConj '' ball 0 1 = ball 0 1 := by
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_ball_zero_iff] at hw ⊢
    rwa [norm_planeConj]
  · intro hv
    refine ⟨planeConj v, ?_, planeConj_planeConj v⟩
    rw [mem_ball_zero_iff] at hv ⊢
    rwa [norm_planeConj]

/-- The reflection of the plane maps the closed unit disc onto itself. -/
theorem planeConj_image_closedBall : planeConj '' closedBall 0 1 = closedBall 0 1 := by
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_closedBall_zero_iff] at hw ⊢
    rwa [norm_planeConj]
  · intro hv
    refine ⟨planeConj v, ?_, planeConj_planeConj v⟩
    rw [mem_closedBall_zero_iff] at hv ⊢
    rwa [norm_planeConj]

/-! ### Systems of discs -/

/-- The union over the indices of two concatenated families is the union of the unions. -/
theorem iUnion_fin_append {α β : Type*} {m n : ℕ} (a : Fin m → α) (b : Fin n → α)
    (f : α → Set β) : ⋃ j, f (Fin.append a b j) = (⋃ i, f (a i)) ∪ ⋃ j, f (b j) := by
  ext x
  simp only [mem_iUnion, mem_union]
  constructor
  · rintro ⟨j, hj⟩
    induction j using Fin.addCases with
    | left i => rw [Fin.append_left] at hj; exact Or.inl ⟨i, hj⟩
    | right i => rw [Fin.append_right] at hj; exact Or.inr ⟨i, hj⟩
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact ⟨Fin.castAdd n i, by rwa [Fin.append_left]⟩
    · exact ⟨Fin.natAdd m i, by rwa [Fin.append_right]⟩

/-- Inside an open set containing a planar point there are, for every `n`, open embeddings of
the plane with pairwise disjoint closed unit discs. -/
theorem exists_discs_range_subset {M : Type*} [TopologicalSpace M] {O : Set M} (hO : IsOpen O)
    {x : M} (hx : x ∈ O) (hxp : IsPlanarAt x) (n : ℕ) :
    ∃ D : Fin n → EuclideanSpace ℝ (Fin 2) → M, (∀ j, IsOpenEmbedding (D j)) ∧
      Pairwise (fun i j => Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1)) ∧
      ∀ j, range (D j) ⊆ O := by
  have hx' : IsPlanarAt (⟨x, hx⟩ : O) := (isPlanarAt_subtype_iff hO).1 hxp
  obtain ⟨D, -, hD, hDd, -, -⟩ := exists_discs_points hx' n 0
  refine ⟨fun j v => (D j v : M), fun j => hO.isOpenEmbedding_subtypeVal.comp (hD j), ?_, ?_⟩
  · intro i j hij
    have h : Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1) := hDd hij
    refine disjoint_left.2 ?_
    rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, hvw⟩
    exact disjoint_left.1 h ⟨v, hv, rfl⟩ ⟨w, hw, Subtype.ext hvw⟩
  · rintro j _ ⟨v, rfl⟩
    exact (D j v).2

/-- In the complement of the open discs of a system of discs, a loop of points that are not
planar, followed by a circle-valued map that is continuous on every closed disc whose boundary
circle the loop meets, has degree zero: the loop runs in one boundary circle and contracts in
its disc. -/
theorem degree_eq_zero_of_not_isPlanarAt {M : Type*} [TopologicalSpace M] [T2Space M]
    (hM : ∀ x : M, IsPlanarAt x) {N : ℕ} {E : Fin N → EuclideanSpace ℝ (Fin 2) → M}
    (hE : ∀ j, IsOpenEmbedding (E j))
    (hEd : Pairwise fun i j => Disjoint (E i '' closedBall 0 1) (E j '' closedBall 0 1))
    {u : M → Circle} {c : Circle → ↥(⋃ j, E j '' ball 0 1)ᶜ} (hc : Continuous c)
    (hcp : ∀ z, ¬ IsPlanarAt (c z))
    (hu : ∀ j z, (c z : M) ∈ E j '' sphere 0 1 → ContinuousOn u (E j '' closedBall 0 1))
    (h : Continuous fun z => u (c z)) : Circle.degree ⟨fun z => u (c z), h⟩ = 0 := by
  have hcl : ∀ j, IsClosed (E j '' sphere 0 1) := fun j =>
    ((isCompact_sphere 0 1).image (hE j).continuous).isClosed
  have hd : Pairwise (Disjoint on fun j => E j '' sphere 0 1) := fun i j hij =>
    (hEd hij).mono (image_mono sphere_subset_closedBall) (image_mono sphere_subset_closedBall)
  have hc' : Continuous fun z => (c z : M) := continuous_subtype_val.comp hc
  have hsub : range (fun z => (c z : M)) ⊆ ⋃ j, E j '' sphere 0 1 := by
    rintro _ ⟨z, rfl⟩
    exact (not_isPlanarAt_compl_iUnion_iff hM (fun j => (hE j).continuous) (c z)).1 (hcp z)
  obtain ⟨j, hj⟩ := FinitePieces.exists_subset hcl hd (isConnected_range hc') hsub
  have hmem : ∀ z, (c z : M) ∈ E j '' closedBall 0 1 := fun z =>
    image_mono sphere_subset_closedBall (hj (mem_range_self z))
  exact Circle.degree_eq_zero_of_forall_mem_image_closedBall (hE j).isEmbedding
    (hu j 1 (hj (mem_range_self 1))) hc' hmem h

/-! ### The normal form on a coherent pair -/

/-- **Normal form with two marked circles, up to signs.**  Let `S` be a surface of type
`(g, n + 2, 0)` with two disjoint embedded circles `a₁`, `a₂` of points that are not planar,
and `E₁`, `E₂` two open embeddings of the plane into the standard surface of genus `g` with
disjoint closed unit discs.  Then there are `n` further disc charts `D j`, whose ranges miss the
two closed discs, and a homeomorphism of `S` onto the complement of all the open discs that
carries `a₁ z` to `E₁ (z ^ ε₁)` and `a₂ z` to `E₂ (z ^ ε₂)` for two signs `ε₁`, `ε₂`; moreover
a circle-valued map `u` that is continuous off the two open discs, read on `S` through the
homeomorphism, has degree zero along every other loop of points of `S` that are not planar. -/
theorem IsOfType.exists_homeomorph_compl_pair {S : Type*} [TopologicalSpace S] {g n : ℕ}
    (hS : IsOfType S g (n + 2) 0) {a₁ a₂ : Circle → S} (hc₁ : Continuous a₁)
    (hc₂ : Continuous a₂) (ha₁ : Injective a₁) (ha₂ : Injective a₂)
    (hdisj : Disjoint (range a₁) (range a₂)) (hp : ∀ x ∈ range a₁ ∪ range a₂, ¬ IsPlanarAt x)
    {E₁ E₂ : EuclideanSpace ℝ (Fin 2) → standard g} (hE₁ : IsOpenEmbedding E₁)
    (hE₂ : IsOpenEmbedding E₂) (hE : Disjoint (E₁ '' closedBall 0 1) (E₂ '' closedBall 0 1))
    {u : standard g → Circle} (hu : ContinuousOn u (E₁ '' ball 0 1 ∪ E₂ '' ball 0 1)ᶜ) :
    ∃ (D : Fin n → EuclideanSpace ℝ (Fin 2) → standard g)
      (H : S ≃ₜ ↥(E₁ '' ball 0 1 ∪ E₂ '' ball 0 1 ∪ ⋃ j, D j '' ball 0 1)ᶜ) (ε₁ ε₂ : ℤˣ),
      (∀ j, IsOpenEmbedding (D j)) ∧
      Pairwise (fun i j => Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1)) ∧
      (∀ j, range (D j) ⊆ (E₁ '' closedBall 0 1 ∪ E₂ '' closedBall 0 1)ᶜ) ∧
      (∀ z, (H (a₁ z) : standard g) = E₁ (circlePlane (z ^ (ε₁ : ℤ)))) ∧
      (∀ z, (H (a₂ z) : standard g) = E₂ (circlePlane (z ^ (ε₂ : ℤ)))) ∧
      ∀ (δ : C(Circle, S)) (h : Continuous fun z => u (H (δ z))), (∀ z, ¬ IsPlanarAt (δ z)) →
        (∀ z, δ z ∉ range a₁ ∪ range a₂) → Circle.degree ⟨fun z => u (H (δ z)), h⟩ = 0 := by
  classical
  have : ConnectedSpace (standard g) :=
    isConnected_iff_connectedSpace.1 (StandardModel.isPathConnected_carrier g).isConnected
  have hMp : ∀ x : standard g, IsPlanarAt x := fun x => StandardModel.exists_chart g x
  have hcl₁ : IsClosed (E₁ '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image hE₁.continuous).isClosed
  have hcl₂ : IsClosed (E₂ '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image hE₂.continuous).isClosed
  -- a point off the two closed discs, and `n` discs around it
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ ∈ (E₁ '' closedBall 0 1 ∪ E₂ '' closedBall 0 1)ᶜ := by
    by_contra hcon
    have hcov : (univ : Set (standard g)) ⊆ E₁ '' closedBall 0 1 ∪ E₂ '' closedBall 0 1 :=
      fun x _ => by_contra fun hx => hcon ⟨x, hx⟩
    obtain ⟨y, -, hy1, hy2⟩ := isPreconnected_closed_iff.1 isPreconnected_univ _ _ hcl₁ hcl₂ hcov
      ⟨E₁ 0, mem_univ _, mem_image_of_mem _ (mem_closedBall_self zero_le_one)⟩
      ⟨E₂ 0, mem_univ _, mem_image_of_mem _ (mem_closedBall_self zero_le_one)⟩
    exact disjoint_left.1 hE hy1 hy2
  obtain ⟨D, hD, hDd, hDr⟩ :=
    exists_discs_range_subset (hcl₁.union hcl₂).isOpen_compl hx₀ (hMp x₀) n
  -- the system of all `2 + n` discs
  set E : Fin (2 + n) → EuclideanSpace ℝ (Fin 2) → standard g := Fin.append ![E₁, E₂] D with hEdef
  have hEL : ∀ i : Fin 2, E (Fin.castAdd n i) = ![E₁, E₂] i := fun i => by
    rw [hEdef, Fin.append_left]
  have hE0 : E (Fin.castAdd n 0) = E₁ := hEL 0
  have hE1 : E (Fin.castAdd n 1) = E₂ := hEL 1
  have hER : ∀ i, E (Fin.natAdd 2 i) = D i := fun i => by rw [hEdef, Fin.append_right]
  have hEo : ∀ j, IsOpenEmbedding (E j) := by
    intro j
    induction j using Fin.addCases with
    | left i =>
      rw [hEL]
      fin_cases i
      · exact hE₁
      · exact hE₂
    | right i => rw [hER]; exact hD i
  have hL : ∀ i : Fin 2, E (Fin.castAdd n i) '' closedBall 0 1 ⊆
      E₁ '' closedBall 0 1 ∪ E₂ '' closedBall 0 1 := by
    intro i
    rw [hEL]
    fin_cases i
    · exact subset_union_left
    · exact subset_union_right
  have hR : ∀ i : Fin n, E (Fin.natAdd 2 i) '' closedBall 0 1 ⊆
      (E₁ '' closedBall 0 1 ∪ E₂ '' closedBall 0 1)ᶜ := by
    intro i
    rw [hER]
    exact (image_subset_range _ _).trans (hDr i)
  have hEd : Pairwise fun i j => Disjoint (E i '' closedBall 0 1) (E j '' closedBall 0 1) := by
    intro i j hij
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        rw [hEL, hEL]
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact hE
        · exact hE.symm
        · exact absurd rfl hij
      | right j => exact Disjoint.mono (hL i) (hR j) disjoint_compl_right
    | right i =>
      induction j using Fin.addCases with
      | left j => exact Disjoint.mono (hR i) (hL j) disjoint_compl_left
      | right j =>
        rw [hER, hER]
        exact hDd fun h => hij (congrArg (Fin.natAdd 2) h)
  -- the normal form
  have hS' : IsOfType S g (2 + n) 0 := by rwa [Nat.add_comm]
  obtain ⟨H, ε, hH⟩ := hS'.exists_homeomorph_compl_discs_of_circles (γ := ![a₁, a₂])
    (by intro i; fin_cases i; exacts [hc₁, hc₂]) (by intro i; fin_cases i; exacts [ha₁, ha₂])
    (by
      intro i z
      fin_cases i
      · exact hp _ (Or.inl (mem_range_self z))
      · exact hp _ (Or.inr (mem_range_self z)))
    (by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hdisj
      · exact hdisj.symm
      · exact absurd rfl hij)
    ⟨Homeomorph.refl _⟩ hEo hEd
  have hH₁ : ∀ z, (H (a₁ z) : standard g) = E₁ (circlePlane (z ^ ((ε 0 : ℤˣ) : ℤ))) := by
    intro z
    have h := hH 0 z
    rwa [hE0] at h
  have hH₂ : ∀ z, (H (a₂ z) : standard g) = E₂ (circlePlane (z ^ ((ε 1 : ℤˣ) : ℤ))) := by
    intro z
    have h := hH 1 z
    rwa [hE1] at h
  have hpow : ∀ (e : ℤˣ) (w : Circle), (w ^ (e : ℤ)) ^ (e : ℤ) = w := fun e w => by
    rw [← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one]
  have hset : ⋃ j, E j '' ball 0 1 = E₁ '' ball 0 1 ∪ E₂ '' ball 0 1 ∪ ⋃ j, D j '' ball 0 1 := by
    rw [hEdef, iUnion_fin_append ![E₁, E₂] D fun e => e '' ball 0 1]
    congr 1
    ext x
    simp [Fin.exists_fin_two]
  refine ⟨D, H.trans (Homeomorph.setCongr (congrArg compl hset)), ε 0, ε 1, hD, hDd, hDr, hH₁, hH₂,
    fun δ h hδp hδa => ?_⟩
  -- degree zero along the other boundary loops
  refine degree_eq_zero_of_not_isPlanarAt (c := fun z => H (δ z)) hMp hEo hEd
    (H.continuous.comp δ.continuous) (fun z => ?_) (fun j z hz => ?_) h
  · rw [isPlanarAt_homeomorph_iff]
    exact hδp z
  · induction j using Fin.addCases with
    | left i =>
      exfalso
      obtain ⟨v, hv, hvz⟩ := hz
      rw [← range_circlePlane] at hv
      obtain ⟨w, rfl⟩ := hv
      fin_cases i
      · refine hδa z (Or.inl ⟨w ^ ((ε 0 : ℤˣ) : ℤ), H.injective (Subtype.ext ?_)⟩)
        rw [hH₁, hpow, ← hvz]
        exact congrArg (fun e => e (circlePlane w)) hE0.symm
      · refine hδa z (Or.inr ⟨w ^ ((ε 1 : ℤˣ) : ℤ), H.injective (Subtype.ext ?_)⟩)
        rw [hH₂, hpow, ← hvz]
        exact congrArg (fun e => e (circlePlane w)) hE1.symm
    | right i =>
      refine hu.mono ((hR i).trans (compl_subset_compl.2 ?_))
      exact union_subset_union (image_mono ball_subset_closedBall)
        (image_mono ball_subset_closedBall)

/-- **Normal form on a coherent pair of discs.**  Let `S` be a surface of type `(g, n + 2, 0)`
with two disjoint embedded circles `a₁`, `a₂` of points that are not planar, such that every map
from `S` to the circle with degree zero along the other boundary loops has opposite degrees
along `a₁` and `a₂`.  Let `E₁`, `E₂` be a coherent pair of disc charts of the standard surface of
genus `g`.  Then there are `n` further disc charts `D j`, whose ranges miss the two closed discs
of the pair, and a homeomorphism of `S` onto the complement of all the open discs that carries
`a₁ z` to `E₁ z` and `a₂ z` to `E₂ z⁻¹`. -/
theorem IsOfType.exists_homeomorph_compl_coherentPair {S : Type*} [TopologicalSpace S]
    {g n : ℕ} (hS : IsOfType S g (n + 2) 0) (a₁ a₂ : C(Circle, S)) (ha₁ : Injective a₁)
    (ha₂ : Injective a₂) (hdisj : Disjoint (range a₁) (range a₂))
    (hp : ∀ x ∈ range a₁ ∪ range a₂, ¬ IsPlanarAt x)
    (hc : ∀ f : C(S, Circle),
      (∀ δ : C(Circle, S), (∀ z, ¬ IsPlanarAt (δ z)) → (∀ z, δ z ∉ range a₁ ∪ range a₂) →
        Circle.degree (f.comp δ) = 0) →
      Circle.degree (f.comp a₁) + Circle.degree (f.comp a₂) = 0)
    {E₁ E₂ : EuclideanSpace ℝ (Fin 2) → standard g} (hE : IsCoherentPair E₁ E₂) :
    ∃ (D : Fin n → EuclideanSpace ℝ (Fin 2) → standard g)
      (H : S ≃ₜ ↥(E₁ '' ball 0 1 ∪ E₂ '' ball 0 1 ∪ ⋃ j, D j '' ball 0 1)ᶜ),
      (∀ j, IsOpenEmbedding (D j)) ∧
      Pairwise (fun i j => Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1)) ∧
      (∀ j, range (D j) ⊆ (E₁ '' closedBall 0 1 ∪ E₂ '' closedBall 0 1)ᶜ) ∧
      (∀ z, (H (a₁ z) : standard g) = E₁ (circlePlane z)) ∧
      ∀ z, (H (a₂ z) : standard g) = E₂ (circlePlane z⁻¹) := by
  obtain ⟨u, hu, h₁, h₂, hd₁, hd₂⟩ := hE.exists_degree
  obtain ⟨m, hm⟩ := hE.exists_mirror
  obtain ⟨D, H, ε₁, ε₂, hD, hDd, hDr, hH₁, hH₂, hδ⟩ := hS.exists_homeomorph_compl_pair
    a₁.continuous a₂.continuous ha₁ ha₂ hdisj hp hE.isOpenEmbedding₁ hE.isOpenEmbedding₂
    hE.disjoint hu
  -- the circle-valued map of the pair, read on `S`, and its degrees along the two circles
  have hmem : ∀ x, (H x : standard g) ∈ (E₁ '' ball 0 1 ∪ E₂ '' ball 0 1)ᶜ :=
    fun x hx => (H x).2 (Or.inl hx)
  let f : C(S, Circle) :=
    ⟨fun x => u (H x), hu.comp_continuous (continuous_subtype_val.comp H.continuous) hmem⟩
  have hf₁ : Circle.degree (f.comp a₁) = ε₁ := by
    have e : f.comp a₁ = (⟨_, h₁⟩ : C(Circle, Circle)).comp
        ⟨fun z => z ^ (ε₁ : ℤ), continuous_zpow _⟩ := by
      ext z
      show ((u (H (a₁ z)) : Circle) : ℂ) = u (E₁ (circlePlane (z ^ (ε₁ : ℤ))))
      rw [hH₁]
    rw [e, Circle.degree_comp, hd₁, Circle.degree_zpow, one_mul]
  have hf₂ : Circle.degree (f.comp a₂) = ε₂ := by
    have e : f.comp a₂ = (⟨_, h₂⟩ : C(Circle, Circle)).comp
        ⟨fun z => z ^ (ε₂ : ℤ), continuous_zpow _⟩ := by
      ext z
      show ((u (H (a₂ z)) : Circle) : ℂ) = u (E₂ (circlePlane (z ^ (ε₂ : ℤ))))
      rw [hH₂]
    rw [e, Circle.degree_comp, hd₂, Circle.degree_zpow, one_mul]
  have hsum : (ε₁ : ℤ) + ε₂ = 0 := by
    rw [← hf₁, ← hf₂]
    exact hc f fun δ hδp hδa => hδ δ (f.continuous.comp δ.continuous) hδp hδa
  rcases Int.units_eq_one_or ε₁ with h1 | h1
  · -- the signs are `1` and `-1`
    have h2 : (ε₂ : ℤ) = -1 := by
      rw [h1, Units.val_one] at hsum
      omega
    refine ⟨D, H, hD, hDd, hDr, fun z => ?_, fun z => ?_⟩
    · rw [hH₁, h1, Units.val_one, zpow_one]
    · rw [hH₂, h2, zpow_neg_one]
  · -- the signs are `-1` and `1`: reflect the pair
    have h2 : (ε₂ : ℤ) = 1 := by
      rw [h1, Units.val_neg, Units.val_one] at hsum
      omega
    have hm₁ : (fun v => m (E₁ v)) = E₁ ∘ planeConj := funext fun v => (hm v).1
    have hm₂ : (fun v => m (E₂ v)) = E₂ ∘ planeConj := funext fun v => (hm v).2
    have hb₁ : m '' (E₁ '' ball 0 1) = E₁ '' ball 0 1 := by
      rw [image_image, hm₁, image_comp, planeConj_image_ball]
    have hb₂ : m '' (E₂ '' ball 0 1) = E₂ '' ball 0 1 := by
      rw [image_image, hm₂, image_comp, planeConj_image_ball]
    have hcb : m '' (E₁ '' closedBall 0 1 ∪ E₂ '' closedBall 0 1) =
        E₁ '' closedBall 0 1 ∪ E₂ '' closedBall 0 1 := by
      rw [image_union, image_image, image_image, hm₁, hm₂, image_comp, image_comp,
        planeConj_image_closedBall]
    have hW : m '' (E₁ '' ball 0 1 ∪ E₂ '' ball 0 1 ∪ ⋃ j, D j '' ball 0 1) =
        E₁ '' ball 0 1 ∪ E₂ '' ball 0 1 ∪ ⋃ j, (fun v => m (D j v)) '' ball 0 1 := by
      rw [image_union, image_union, hb₁, hb₂, image_iUnion]
      simp only [image_image]
    have hW' : m '' (E₁ '' ball 0 1 ∪ E₂ '' ball 0 1 ∪ ⋃ j, D j '' ball 0 1)ᶜ =
        (E₁ '' ball 0 1 ∪ E₂ '' ball 0 1 ∪ ⋃ j, (fun v => m (D j v)) '' ball 0 1)ᶜ := by
      rw [image_compl_eq m.bijective, hW]
    refine ⟨fun j v => m (D j v), H.trans ((m.image _).trans (Homeomorph.setCongr hW')),
      fun j => m.isOpenEmbedding.comp (hD j), ?_, ?_, fun z => ?_, fun z => ?_⟩
    · intro i j hij
      have h : Disjoint (m '' (D i '' closedBall 0 1)) (m '' (D j '' closedBall 0 1)) :=
        (disjoint_image_iff m.injective).2 (hDd hij)
      rwa [image_image, image_image] at h
    · rintro j _ ⟨v, rfl⟩ hv
      rw [← hcb] at hv
      exact hDr j (mem_range_self v) ((m.injective.mem_set_image).1 hv)
    · show m (H (a₁ z)) = E₁ (circlePlane z)
      rw [hH₁, h1, (hm _).1, planeConj_circlePlane, Units.val_neg, Units.val_one,
        zpow_neg_one, inv_inv]
    · show m (H (a₂ z)) = E₂ (circlePlane z⁻¹)
      rw [hH₂, h2, (hm _).2, planeConj_circlePlane, zpow_one]

/-! ### Pasting the two sides of a handle -/

/-- **One side of a handle decomposition.**  Let a space `Y` be covered by a set `Sg` and a
closed set `T` which meet in two circles `cu`, `cd`, and let `lam` identify `Sg` with the
complement of two open discs `E₁`, `E₂` of a space `M`, the circles `cu`, `cd` being the boundary
circles of the discs in their standard parametrisations.  Let `D j` be disc charts of `M` whose
ranges miss the two closed discs and `H` a homeomorphism of a space `S` onto the complement of
all the open discs.  Then `lam⁻¹ ∘ H` embeds `S` in `Y`, the charts `lam⁻¹ ∘ D j` are disc charts
of `Y` off `T`, the image of `S` is `Sg` without their open discs, and the points of `S` over
the two circles of the pair go to the corresponding points of `cu` and `cd`. -/
theorem exists_embedding_of_handle_side {Y M S : Type*} [TopologicalSpace Y]
    [TopologicalSpace M] [TopologicalSpace S] {Sg T : Set Y} (hT : IsClosed T)
    (hcov : Sg ∪ T = univ) {cu cd : Circle → Y} (hint : Sg ∩ T = range cu ∪ range cd)
    {E₁ E₂ : EuclideanSpace ℝ (Fin 2) → M} (lam : ↥Sg ≃ₜ ↥(E₁ '' ball 0 1 ∪ E₂ '' ball 0 1)ᶜ)
    (hlu : ∀ x : ↥Sg, ∀ z, (x : Y) = cu z → (lam x : M) = E₁ (circlePlane z))
    (hld : ∀ x : ↥Sg, ∀ z, (x : Y) = cd z → (lam x : M) = E₂ (circlePlane z))
    {n : ℕ} {D : Fin n → EuclideanSpace ℝ (Fin 2) → M} (hD : ∀ j, IsOpenEmbedding (D j))
    (hDd : Pairwise fun i j => Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1))
    (hDr : ∀ j, range (D j) ⊆ (E₁ '' closedBall 0 1 ∪ E₂ '' closedBall 0 1)ᶜ)
    (H : S ≃ₜ ↥(E₁ '' ball 0 1 ∪ E₂ '' ball 0 1 ∪ ⋃ j, D j '' ball 0 1)ᶜ) :
    ∃ (Ψ : S → Y) (F : Fin n → EuclideanSpace ℝ (Fin 2) → Y), Continuous Ψ ∧ Injective Ψ ∧
      (∀ j, IsOpenEmbedding (F j)) ∧
      Pairwise (fun i j => Disjoint (F i '' closedBall 0 1) (F j '' closedBall 0 1)) ∧
      (∀ j, range (F j) ⊆ Tᶜ) ∧ range Ψ = Sg \ ⋃ j, F j '' ball 0 1 ∧
      (∀ x z, (H x : M) = E₁ (circlePlane z) → Ψ x = cu z) ∧
      ∀ x z, (H x : M) = E₂ (circlePlane z) → Ψ x = cd z := by
  have hb : (E₁ '' closedBall 0 1 ∪ E₂ '' closedBall 0 1)ᶜ ⊆
      (E₁ '' ball 0 1 ∪ E₂ '' ball 0 1)ᶜ :=
    compl_subset_compl.2 (union_subset_union (image_mono ball_subset_closedBall)
      (image_mono ball_subset_closedBall))
  have hcuS : ∀ z, cu z ∈ Sg ∩ T := fun z => hint ▸ Or.inl (mem_range_self z)
  have hcdS : ∀ z, cd z ∈ Sg ∩ T := fun z => hint ▸ Or.inr (mem_range_self z)
  -- the points of `Sg` in `T` lie over the two closed discs
  have hkey : ∀ y : ↥Sg, (y : Y) ∈ T →
      (lam y : M) ∈ E₁ '' closedBall 0 1 ∪ E₂ '' closedBall 0 1 := by
    intro y hy
    have hmem : (y : Y) ∈ range cu ∪ range cd := hint ▸ ⟨y.2, hy⟩
    rcases hmem with ⟨z, hz⟩ | ⟨z, hz⟩
    · exact Or.inl ⟨circlePlane z, mem_closedBall_zero_iff.2 (norm_circlePlane z).le,
        (hlu y z hz.symm).symm⟩
    · exact Or.inr ⟨circlePlane z, mem_closedBall_zero_iff.2 (norm_circlePlane z).le,
        (hld y z hz.symm).symm⟩
  have hHb : ∀ x : S, (H x : M) ∈ (E₁ '' ball 0 1 ∪ E₂ '' ball 0 1)ᶜ :=
    fun x hx => (H x).2 (Or.inl hx)
  have hDb : ∀ j v, D j v ∈ (E₁ '' ball 0 1 ∪ E₂ '' ball 0 1)ᶜ :=
    fun j v => hb (hDr j (mem_range_self v))
  let Ψ : S → Y := fun x => (lam.symm ⟨H x, hHb x⟩ : Y)
  let F : Fin n → EuclideanSpace ℝ (Fin 2) → Y := fun j v => (lam.symm ⟨D j v, hDb j v⟩ : Y)
  have hF_of : ∀ (y : ↥Sg) j v, (lam y : M) = D j v → (y : Y) = F j v := by
    intro y j v h
    have hy : y = lam.symm ⟨D j v, hDb j v⟩ := by
      rw [Homeomorph.eq_symm_apply]
      exact Subtype.ext h
    rw [hy]
  have hΨ_of : ∀ (y : ↥Sg) x, (lam y : M) = H x → (y : Y) = Ψ x := by
    intro y x h
    have hy : y = lam.symm ⟨H x, hHb x⟩ := by
      rw [Homeomorph.eq_symm_apply]
      exact Subtype.ext h
    rw [hy]
  have hFT : ∀ j v, F j v ∉ T := by
    intro j v hT'
    have h := hkey (lam.symm ⟨D j v, hDb j v⟩) hT'
    rw [lam.apply_symm_apply] at h
    exact hDr j (mem_range_self v) h
  refine ⟨Ψ, F, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact continuous_subtype_val.comp (lam.symm.continuous.comp
      ((continuous_subtype_val.comp H.continuous).subtype_mk _))
  · intro x x' h
    have h1 : lam.symm ⟨H x, hHb x⟩ = lam.symm ⟨H x', hHb x'⟩ := Subtype.ext h
    exact H.injective (Subtype.ext (Subtype.mk.inj (lam.symm.injective h1)))
  · intro j
    have hemb : IsEmbedding (F j) := IsEmbedding.subtypeVal.comp
      (lam.symm.isEmbedding.comp ((hD j).isEmbedding.codRestrict _ (hDb j)))
    refine ⟨hemb, ?_⟩
    have hR : IsOpen {y : ↥Sg | (lam y : M) ∈ range (D j)} :=
      (hD j).isOpen_range.preimage (continuous_subtype_val.comp lam.continuous)
    obtain ⟨V, hV, hVR⟩ := isOpen_induced_iff.1 hR
    have hrange : range (F j) = V ∩ Tᶜ := by
      ext y
      constructor
      · rintro ⟨v, rfl⟩
        refine ⟨?_, hFT j v⟩
        have h : lam.symm ⟨D j v, hDb j v⟩ ∈ Subtype.val ⁻¹' V := by
          rw [hVR]
          show (lam (lam.symm ⟨D j v, hDb j v⟩)).1 ∈ range (D j)
          rw [lam.apply_symm_apply]
          exact mem_range_self v
        exact h
      · rintro ⟨hyV, hyT⟩
        have hyS : y ∈ Sg := (hcov ▸ mem_univ y : y ∈ Sg ∪ T).resolve_right hyT
        have h : (⟨y, hyS⟩ : ↥Sg) ∈ Subtype.val ⁻¹' V := hyV
        rw [hVR] at h
        obtain ⟨v, hv⟩ := h
        exact ⟨v, (hF_of ⟨y, hyS⟩ j v hv.symm).symm⟩
    rw [hrange]
    exact hV.inter hT.isOpen_compl
  · intro i j hij
    refine disjoint_left.2 ?_
    rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, hvw⟩
    have h1 : lam.symm ⟨D j w, hDb j w⟩ = lam.symm ⟨D i v, hDb i v⟩ := Subtype.ext hvw
    have h2 : D j w = D i v := congrArg Subtype.val (lam.symm.injective h1)
    exact disjoint_left.1 (hDd hij) ⟨v, hv, rfl⟩ ⟨w, hw, h2⟩
  · rintro j _ ⟨v, rfl⟩
    exact hFT j v
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨(lam.symm ⟨H x, hHb x⟩).2, ?_⟩
      rw [mem_iUnion]
      rintro ⟨j, v, hv, hvx⟩
      have h1 : lam.symm ⟨D j v, hDb j v⟩ = lam.symm ⟨H x, hHb x⟩ := Subtype.ext hvx
      have h2 : D j v = H x := congrArg Subtype.val (lam.symm.injective h1)
      exact (H x).2 (Or.inr (mem_iUnion.2 ⟨j, v, hv, h2⟩))
    · rintro ⟨hyS, hyF⟩
      have hw : (lam ⟨y, hyS⟩ : M) ∈
          (E₁ '' ball 0 1 ∪ E₂ '' ball 0 1 ∪ ⋃ j, D j '' ball 0 1)ᶜ := by
        rintro (h | h)
        · exact (lam ⟨y, hyS⟩).2 h
        · obtain ⟨j, v, hv, hvy⟩ := mem_iUnion.1 h
          exact hyF (mem_iUnion.2 ⟨j, v, hv, (hF_of ⟨y, hyS⟩ j v hvy.symm).symm⟩)
      refine ⟨H.symm ⟨_, hw⟩, (hΨ_of ⟨y, hyS⟩ _ ?_).symm⟩
      rw [H.apply_symm_apply]
  · intro x z h
    exact (hΨ_of ⟨cu z, (hcuS z).1⟩ x ((hlu _ z rfl).trans h.symm)).symm
  · intro x z h
    exact (hΨ_of ⟨cd z, (hcdS z).1⟩ x ((hld _ z rfl).trans h.symm)).symm

/-- **Pasting two embeddings.**  Let `A` and `B` be compact subsets of a Hausdorff space and
`ΨA`, `ΨB` continuous injective maps from `A` and from `B` to a Hausdorff space which agree on
`A ∩ B` and take a common value only there.  Then they paste to a homeomorphism of `A ∪ B` onto
the union of their images. -/
theorem exists_homeomorph_union_of_agree {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] {A B : Set X} (hA : IsCompact A) (hB : IsCompact B)
    {ΨA : ↥A → Y} {ΨB : ↥B → Y} (hcA : Continuous ΨA) (hcB : Continuous ΨB)
    (hiA : Injective ΨA) (hiB : Injective ΨB)
    (hagree : ∀ x (ha : x ∈ A) (hb : x ∈ B), ΨA ⟨x, ha⟩ = ΨB ⟨x, hb⟩)
    (hcross : ∀ (x : ↥A) (y : ↥B), ΨA x = ΨB y → (x : X) = y) :
    ∃ Ψ : ↥(A ∪ B) ≃ₜ ↥(range ΨA ∪ range ΨB),
      (∀ (x : ↥(A ∪ B)) (ha : (x : X) ∈ A), (Ψ x : Y) = ΨA ⟨x, ha⟩) ∧
      ∀ (x : ↥(A ∪ B)) (hb : (x : X) ∈ B), (Ψ x : Y) = ΨB ⟨x, hb⟩ := by
  classical
  let ψ : ↥(A ∪ B) → Y := fun x =>
    if h : (x : X) ∈ A then ΨA ⟨x, h⟩ else ΨB ⟨x, x.2.resolve_left h⟩
  have hψA : ∀ (x : ↥(A ∪ B)) (ha : (x : X) ∈ A), ψ x = ΨA ⟨x, ha⟩ := fun x ha => dif_pos ha
  have hψB : ∀ (x : ↥(A ∪ B)) (hb : (x : X) ∈ B), ψ x = ΨB ⟨x, hb⟩ := by
    intro x hb
    by_cases ha : (x : X) ∈ A
    · rw [hψA x ha]
      exact hagree x ha hb
    · exact dif_neg ha
  have hcont : Continuous ψ := by
    have hA' : IsClosed {x : ↥(A ∪ B) | (x : X) ∈ A} := hA.isClosed.preimage continuous_subtype_val
    have hB' : IsClosed {x : ↥(A ∪ B) | (x : X) ∈ B} := hB.isClosed.preimage continuous_subtype_val
    have h1 : ContinuousOn ψ {x : ↥(A ∪ B) | (x : X) ∈ A} := by
      rw [continuousOn_iff_continuous_domRestrict]
      have h : ({x : ↥(A ∪ B) | (x : X) ∈ A}).domRestrict ψ =
          fun x => ΨA ⟨x.1, x.2⟩ := funext fun x => hψA x.1 x.2
      rw [h]
      exact hcA.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    have h2 : ContinuousOn ψ {x : ↥(A ∪ B) | (x : X) ∈ B} := by
      rw [continuousOn_iff_continuous_domRestrict]
      have h : ({x : ↥(A ∪ B) | (x : X) ∈ B}).domRestrict ψ =
          fun x => ΨB ⟨x.1, x.2⟩ := funext fun x => hψB x.1 x.2
      rw [h]
      exact hcB.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    have h3 := h1.union_of_isClosed h2 hA' hB'
    have hun : {x : ↥(A ∪ B) | (x : X) ∈ A} ∪ {x : ↥(A ∪ B) | (x : X) ∈ B} = univ :=
      eq_univ_of_forall fun x => x.2
    rw [hun] at h3
    exact continuousOn_univ.1 h3
  have hinj : Injective ψ := by
    intro x y hxy
    rcases x.2 with ha | hb <;> rcases y.2 with ha' | hb'
    · rw [hψA x ha, hψA y ha'] at hxy
      exact Subtype.ext (Subtype.mk.inj (hiA hxy))
    · rw [hψA x ha, hψB y hb'] at hxy
      exact Subtype.ext (hcross _ _ hxy)
    · rw [hψB x hb, hψA y ha'] at hxy
      exact Subtype.ext (hcross _ _ hxy.symm).symm
    · rw [hψB x hb, hψB y hb'] at hxy
      exact Subtype.ext (Subtype.mk.inj (hiB hxy))
  have hmem : ∀ x, ψ x ∈ range ΨA ∪ range ΨB := by
    intro x
    rcases x.2 with ha | hb
    · exact Or.inl ⟨⟨x, ha⟩, (hψA x ha).symm⟩
    · exact Or.inr ⟨⟨x, hb⟩, (hψB x hb).symm⟩
  let ψ' : ↥(A ∪ B) → ↥(range ΨA ∪ range ΨB) := fun x => ⟨ψ x, hmem x⟩
  have hinj' : Injective ψ' := fun x y h => hinj (congrArg Subtype.val h)
  have hsurj' : Surjective ψ' := by
    rintro ⟨y, ⟨a, rfl⟩ | ⟨b, rfl⟩⟩
    · exact ⟨⟨a, Or.inl a.2⟩, Subtype.ext (hψA _ a.2)⟩
    · exact ⟨⟨b, Or.inr b.2⟩, Subtype.ext (hψB _ b.2)⟩
  have : CompactSpace ↥(A ∪ B) := isCompact_iff_compactSpace.1 (hA.union hB)
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ' ⟨hinj', hsurj'⟩)
    (hcont.subtype_mk _), hψA, hψB⟩

/-- **Union along two circles: a handle.**  Let `A` of type `(g, n + 2, 0)` and `B` of type
`(0, 3, 0)` be subsets of a Hausdorff space whose intersection consists of two disjoint embedded
circles of non-planar points of `A` and of `B`, parametrised by `a₁`, `a₂` in `A` and by the same
maps `b₁`, `b₂` in `B`.  Suppose that every map from `A` to the circle with degree zero along
all other boundary loops of `A` has opposite degrees along `a₁` and `a₂`, and likewise for `B`.
Then `A ∪ B` has type `(g + 1, n + 1, 0)`. -/
theorem IsOfType.union_of_inter_eq_two_circles {X : Type*} [TopologicalSpace X] [T2Space X]
    {A B : Set X} {g n : ℕ} (hA : IsOfType ↥A g (n + 2) 0) (hB : IsOfType ↥B 0 3 0)
    (a₁ a₂ : C(Circle, ↥A)) (b₁ b₂ : C(Circle, ↥B))
    (h₁ : ∀ z, (a₁ z : X) = b₁ z) (h₂ : ∀ z, (a₂ z : X) = b₂ z)
    (ha₁ : Injective a₁) (ha₂ : Injective a₂) (hdisj : Disjoint (range a₁) (range a₂))
    (hAB : A ∩ B = Subtype.val '' (range a₁ ∪ range a₂))
    (hpA : ∀ x ∈ range a₁ ∪ range a₂, ¬ IsPlanarAt x)
    (hpB : ∀ x ∈ range b₁ ∪ range b₂, ¬ IsPlanarAt x)
    (hcA : ∀ f : C(↥A, Circle),
      (∀ δ : C(Circle, ↥A), (∀ z, ¬ IsPlanarAt (δ z)) → (∀ z, δ z ∉ range a₁ ∪ range a₂) →
        Circle.degree (f.comp δ) = 0) →
      Circle.degree (f.comp a₁) + Circle.degree (f.comp a₂) = 0)
    (hcB : ∀ f : C(↥B, Circle),
      (∀ δ : C(Circle, ↥B), (∀ z, ¬ IsPlanarAt (δ z)) → (∀ z, δ z ∉ range b₁ ∪ range b₂) →
        Circle.degree (f.comp δ) = 0) →
      Circle.degree (f.comp b₁) + Circle.degree (f.comp b₂) = 0) :
    IsOfType ↥(A ∪ B) (g + 1) (n + 1) 0 := by
  obtain ⟨Eu, Ed, Pn, Ps, Sg, T, cu, cd, lam, tau, hEc, hPc, hSg, hT, hcov, hint, hlu, hld,
    htu, htd⟩ := exists_handle_standard g
  -- the two circles in `B`
  have hb₁ : Injective b₁ := fun z w h => ha₁ (Subtype.ext (by rw [h₁, h₁, h]))
  have hb₂ : Injective b₂ := fun z w h => ha₂ (Subtype.ext (by rw [h₂, h₂, h]))
  have hdisjB : Disjoint (range b₁) (range b₂) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    refine disjoint_left.1 hdisj (mem_range_self z) ⟨w, Subtype.ext ?_⟩
    rw [h₁, h₂, hw]
  -- both sides in normal form on the coherent pairs of the handle
  obtain ⟨D, HA, hD, hDd, hDr, hHA₁, hHA₂⟩ :=
    hA.exists_homeomorph_compl_coherentPair a₁ a₂ ha₁ ha₂ hdisj hpA hcA hEc
  obtain ⟨D', HB, hD', hDd', hDr', hHB₁, hHB₂⟩ :=
    IsOfType.exists_homeomorph_compl_coherentPair (n := 1) hB b₁ b₂ hb₁ hb₂ hdisjB hpB hcB hPc
  obtain ⟨ΨA, FA, hΨAc, hΨAi, hFA, hFAd, hFAr, hΨAr, hΨAu, hΨAd⟩ :=
    exists_embedding_of_handle_side hT hcov hint lam hlu hld hD hDd hDr HA
  obtain ⟨ΨB, FB, hΨBc, hΨBi, hFB, hFBd, hFBr, hΨBr, hΨBu, hΨBd⟩ :=
    exists_embedding_of_handle_side hSg (by rw [union_comm, hcov]) (by rw [inter_comm, hint])
      tau htu htd hD' hDd' hDr' HB
  have hA₁ : ∀ z, ΨA (a₁ z) = cu z := fun z => hΨAu _ _ (hHA₁ z)
  have hA₂ : ∀ z, ΨA (a₂ z) = cd z⁻¹ := fun z => hΨAd _ _ (hHA₂ z)
  have hB₁ : ∀ z, ΨB (b₁ z) = cu z := fun z => hΨBu _ _ (hHB₁ z)
  have hB₂ : ∀ z, ΨB (b₂ z) = cd z⁻¹ := fun z => hΨBd _ _ (hHB₂ z)
  -- the two embeddings paste
  have hAc : IsCompact A := isCompact_iff_compactSpace.2 hA.compactSpace
  have hBc : IsCompact B := isCompact_iff_compactSpace.2 hB.compactSpace
  have hagree : ∀ x (ha : x ∈ A) (hb : x ∈ B), ΨA ⟨x, ha⟩ = ΨB ⟨x, hb⟩ := by
    intro x ha hb
    have hx : x ∈ Subtype.val '' (range a₁ ∪ range a₂) := hAB ▸ ⟨ha, hb⟩
    obtain ⟨p, ⟨z, rfl⟩ | ⟨z, rfl⟩, rfl⟩ := hx
    · have e : (⟨a₁ z, hb⟩ : ↥B) = b₁ z := Subtype.ext (h₁ z)
      rw [Subtype.coe_eta, e, hA₁, hB₁]
    · have e : (⟨a₂ z, hb⟩ : ↥B) = b₂ z := Subtype.ext (h₂ z)
      rw [Subtype.coe_eta, e, hA₂, hB₂]
  have hcross : ∀ (x : ↥A) (y : ↥B), ΨA x = ΨB y → (x : X) = y := by
    intro x y hxy
    have hx : ΨA x ∈ Sg := (hΨAr ▸ mem_range_self x : ΨA x ∈ Sg \ _).1
    have hy : ΨA x ∈ T := hxy ▸ (hΨBr ▸ mem_range_self y : ΨB y ∈ T \ _).1
    have hmem : ΨA x ∈ range cu ∪ range cd := hint ▸ ⟨hx, hy⟩
    rcases hmem with ⟨z, hz⟩ | ⟨z, hz⟩
    · have e₁ : x = a₁ z := hΨAi (by rw [hA₁, hz])
      have e₂ : y = b₁ z := hΨBi (by rw [hB₁, ← hxy, hz])
      rw [e₁, e₂, h₁]
    · have e₁ : x = a₂ z⁻¹ := hΨAi (by rw [hA₂, inv_inv, hz])
      have e₂ : y = b₂ z⁻¹ := hΨBi (by rw [hB₂, inv_inv, ← hxy, hz])
      rw [e₁, e₂, h₂]
  obtain ⟨Ψ, -, -⟩ := exists_homeomorph_union_of_agree hAc hBc hΨAc hΨBc hΨAi hΨBi hagree hcross
  -- the discs of the union
  have hFBT : ∀ j, range (FB j) ⊆ T := fun j y hy =>
    (hcov ▸ mem_univ y : y ∈ Sg ∪ T).resolve_left (hFBr j hy)
  have hset : range ΨA ∪ range ΨB = ((⋃ j, Fin.append FA FB j '' ball 0 1) ∪
      ((∅ : Finset (standard (g + 1))) : Set (standard (g + 1))))ᶜ := by
    rw [hΨAr, hΨBr, Finset.coe_empty, union_empty,
      iUnion_fin_append FA FB fun e => e '' ball 0 1]
    ext y
    simp only [mem_union, mem_sdiff, mem_compl_iff, not_or]
    constructor
    · rintro (⟨hyS, hyA⟩ | ⟨hyT, hyB⟩)
      · refine ⟨hyA, fun h => ?_⟩
        obtain ⟨j, hj⟩ := mem_iUnion.1 h
        exact hFBr j (image_subset_range _ _ hj) hyS
      · refine ⟨fun h => ?_, hyB⟩
        obtain ⟨j, hj⟩ := mem_iUnion.1 h
        exact hFAr j (image_subset_range _ _ hj) hyT
    · rintro ⟨hyA, hyB⟩
      rcases (hcov ▸ mem_univ y : y ∈ Sg ∪ T) with hyS | hyT
      · exact Or.inl ⟨hyS, hyA⟩
      · exact Or.inr ⟨hyT, hyB⟩
  refine ⟨Fin.append FA FB, ∅, fun j => ?_, fun i j hij => ?_, fun j => ?_, rfl,
    ⟨Ψ.trans (Homeomorph.setCongr hset)⟩⟩
  · induction j using Fin.addCases with
    | left i => rw [Fin.append_left]; exact hFA i
    | right i => rw [Fin.append_right]; exact hFB i
  · induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        rw [Fin.append_left, Fin.append_left]
        exact hFAd fun h => hij (congrArg (Fin.castAdd 1) h)
      | right j =>
        rw [Fin.append_left, Fin.append_right]
        exact Disjoint.mono ((image_subset_range _ _).trans (hFAr i))
          ((image_subset_range _ _).trans (hFBT j)) disjoint_compl_left
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        rw [Fin.append_left, Fin.append_right]
        exact Disjoint.mono ((image_subset_range _ _).trans (hFBT i))
          ((image_subset_range _ _).trans (hFAr j)) disjoint_compl_right
      | right j =>
        rw [Fin.append_right, Fin.append_right]
        exact hFBd fun h => hij (congrArg (Fin.natAdd n) h)
  · rw [Finset.coe_empty]
    exact disjoint_empty _

end Surface
