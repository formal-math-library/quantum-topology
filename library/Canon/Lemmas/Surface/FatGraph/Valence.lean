/-
Removing the unmarked vertices of valence one and two of a representative.
-/
import Canon.Lemmas.Surface.FatGraph.Absorption
import Canon.Lemmas.Surface.FatGraph.Contract.Forest
import Canon.Lemmas.Surface.FatGraph.Contract.Transfer

/-!
# Normal representatives

At an unmarked vertex of valence one or two the edge which is, by widths, the wider one is
collapsed, together with the edges which its absorption takes with it.  The growth does not rise
and there are fewer darts, so every class with a representative has a normal one, unless the
surface has a graph which is a tree or a single unmarked loop.

* `Surface.FatGraph.Represents.exists_card_lt`: removing one such vertex.
* `Surface.FatGraph.Represents.exists_normal`: normal representatives.
-/

noncomputable section

open scoped Classical Manifold Matrix

namespace Surface

namespace FatGraph

/-- Filtering the image of a path most darts of which have images inside a set. -/
theorem filter_flatMap_eq {α β : Type*} {f : α → List β} {p : α → Bool} {r : β → Bool}
    (h : ∀ a, p a = false → (f a).filter r = []) (l : List α) :
    (l.flatMap f).filter r = ((l.filter p).flatMap f).filter r := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases hp : p a with
    | true => simp [hp, ih]
    | false => simp [hp, ih, h a hp]

variable {G : FatGraph}

/-- A map on the darts off the absorbed edge whose images run no more over each dart than the
images of the detours grows no faster. -/
theorem FatMap.growth_le_of_absorbing (g : FatMap G G) {K : FatGraph} [Nonempty K.Dart]
    (g' : FatMap K K) {ι : K.Dart → G.Dart} (hinj : Function.Injective ι) {a : G.Dart}
    (htwo : ∀ x, G.SameVertex a x → x = a ∨ x = G.σ a)
    (hι : ∀ x, ι x ≠ a ∧ ι x ≠ G.τ a)
    (hwidth : ∀ r, g.growth < r → ∃ w, G.IsLength w ∧
      (∀ e, ∑ x, w x * g.matrix x e ≤ r * w e) ∧ ∀ x, G.SameVertex a x → w x ≤ w a)
    (hcount : ∀ x e, (g'.word x).count e ≤
      (g.toWalkMap.wordImage (G.insertWord a (ι x))).count (ι e)) :
    g'.growth ≤ g.growth := by
  refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
  obtain ⟨w, hw, hle, hwide⟩ := hwidth r hr
  rw [g'.growth_eq_transpose]
  refine Matrix.subInvariantRadius_le (fun i j => g'.matrix_nonneg j i)
    ⟨fun x => w (ι x), fun x => hw.1 _, fun e => ?_⟩
  set c : G.Dart → ℝ := fun y =>
    w y * ((g.toWalkMap.wordImage (G.insertWord a y)).count (ι e) : ℝ)
  have hterm : ∀ x, g'.matrix x e * w (ι x) ≤ c (ι x) := fun x => by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 (hcount x e)) (hw.1 _).le
  calc (g'.matrixᵀ *ᵥ fun x => w (ι x)) e ≤ ∑ x, c (ι x) :=
        Finset.sum_le_sum fun x _ => hterm x
    _ = ∑ y ∈ Finset.univ.image ι, c y := (Finset.sum_image fun x _ y _ h => hinj h).symm
    _ ≤ ∑ y ∈ Finset.univ.filter fun y : G.Dart => y ≠ a ∧ y ≠ G.τ a, c y :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => by
          obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hι x⟩)
          fun y _ _ => mul_nonneg (hw.1 y).le (Nat.cast_nonneg _)
    _ ≤ ∑ x, w x * g.matrix x (ι e) := g.sum_insertWord_le hw htwo hwide (ι e)
    _ ≤ r * w (ι e) := hle (ι e)

variable {S : Type} [TopologicalSpace S] [ConnectedSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]
  {o : Manifold.Orientation (𝓡 2) S} {f : HomeoMod o (∅ : Set S)}

/-- An unmarked vertex of valence one or two can be removed without raising the growth. -/
theorem Represents.exists_card_lt {g : FatMap G G} (hg : Represents g f)
    (hS : ∀ G' : FatGraph, Nonempty (G'.blowUp.Thickening ≃ₜ S) →
      ¬ G'.IsContractible Set.univ ∧ ¬ (G'.marked = ∅ ∧ Nat.card G'.Dart = 2))
    {d : G.Dart} (hd : d ∉ G.marked) (hdd : G.σ (G.σ d) = d) :
    ∃ (G' : FatGraph) (g' : FatMap G' G'), Represents g' f ∧ g'.growth ≤ g.growth ∧
      Nat.card G'.Dart < Nat.card G.Dart := by
  obtain ⟨θ, -⟩ := id hg
  obtain ⟨a, hda, hwidth⟩ := g.exists_absorbing hdd
  have haa : G.σ (G.σ a) = a := by
    obtain ⟨n, rfl⟩ := hda.exists_nat_pow_eq
    show ((G.σ * G.σ) * G.σ ^ n) d = (G.σ ^ n) d
    rw [← pow_two, (Commute.pow_pow (Commute.refl G.σ) 2 n).eq, Equiv.Perm.mul_apply, pow_two,
      Equiv.Perm.mul_apply, hdd]
  have ha : a ∉ G.marked := fun k => hd (hda.mem_marked.2 k)
  have htwo : ∀ x, G.SameVertex a x → x = a ∨ x = G.σ a := fun x hx => by
    obtain ⟨n, rfl⟩ := hx.exists_nat_pow_eq
    clear hx
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      rcases ih with h | h <;> rw [h]
      exacts [Or.inr rfl, Or.inl haa]
  obtain ⟨hforest, hcircle⟩ := hS G ⟨θ⟩
  have hloop : ¬ G.SameVertex a (G.τ a) := fun h => hcircle <| by
    have hστ : G.σ a = G.τ a := ((htwo _ h).resolve_left (G.τ_ne a)).symm
    have huniv : ({a, G.τ a} : Set G.Dart) = Set.univ :=
      eq_univ_of_connectedSpace_blowUp θ ⟨a, Or.inl rfl⟩
        (by rintro x (rfl | rfl); exacts [Or.inr hστ, Or.inl (by rw [← hστ, haa])])
        (by rintro x (rfl | rfl); exacts [Or.inr rfl, Or.inl (G.τ_τ a)])
    refine ⟨Set.eq_empty_of_forall_notMem fun x hx => ?_, ?_⟩
    · rcases huniv.ge (Set.mem_univ x) with rfl | rfl
      exacts [ha hx, ha (h.mem_marked.2 hx)]
    · rw [← Set.ncard_univ, ← huniv, Set.ncard_pair (G.τ_ne a).symm]
  set A := g.absorbed a with hAdef
  have hA : G.IsContractible A := hg.isContractible_absorbed ha hloop
  have huniv : A ≠ Set.univ := fun h => hforest (h ▸ hA)
  have haA : a ∈ A := g.mem_absorbed_self a
  have hτA : G.τ a ∈ A := hA.1 a haA
  have hedge : ∀ x, G.OnEdge a x → x ∈ A := by
    rintro x (rfl | rfl)
    exacts [haA, hτA]
  have he : G.IsCollapsibleEdge a := ⟨hloop, ha, by
    by_contra h
    push Not at h
    refine huniv (Set.eq_univ_of_forall fun x => ?_)
    have hP : ({a, G.τ a} : Set G.Dart) = Set.univ :=
      eq_univ_of_connectedSpace_blowUp θ ⟨a, Or.inl rfl⟩
        (by rintro y (rfl | rfl); exacts [Or.inl h.1, Or.inr h.2])
        (by rintro y (rfl | rfl); exacts [Or.inr rfl, Or.inl (G.τ_τ a)])
    exact hedge x (hP.ge (Set.mem_univ x))⟩
  have : ConnectedSpace G.blowUp.Thickening := θ.symm.surjective.connectedSpace θ.symm.continuous
  obtain ⟨x₀, hx₀⟩ := (Set.ne_univ_iff_exists_notMem _).1 huniv
  have hx₀' : ¬ G.OnEdge a x₀ := fun k => hx₀ (hedge _ k)
  obtain ⟨K, ι₁, q₁, hinj₁, hrange₁, -, hreal₁, hfilter₁, hlift₁⟩ :=
    exists_contraction (G := G.collapseEdge he)
      (IsConnected.collapseEdge ⟨⟨x₀⟩, exists_isWalk_of_blowUp exists_isWalk_of_preconnectedSpace⟩
        he)
      (hA.collapseEdge he haA) fun h => hx₀ (h.ge (Set.mem_univ (⟨x₀, hx₀'⟩ : _)))
  set q := (collapseInsert he).comp q₁ with hqdef
  set ι : K.Dart → G.Dart := fun x => (ι₁ x).1
  have hι : ∀ x, ι x ∉ A := fun x => (hrange₁ _).2 ⟨x, rfl⟩
  have hinj : Function.Injective ι := Subtype.val_injective.comp hinj₁
  have hrange : ∀ d, d ∉ A → ∃ x, ι x = d := fun d hd => by
    obtain ⟨x, hx⟩ := (hrange₁ ⟨d, fun k => hd (hedge d k)⟩).1 hd
    exact ⟨x, congrArg Subtype.val hx⟩
  -- the images of the edges of the collapsed graph
  have hword : ∀ x, ((g.comp q).word x).filter (· ∉ A) =
      (g.toWalkMap.wordImage (G.insertWord a (ι x))).filter (· ∉ A) := by
    intro x
    have hcomp : (g.comp q).word x =
        (q₁.word x).flatMap fun y => g.toWalkMap.wordImage (G.insertWord a y.1) := by
      simp only [hqdef, FatMap.comp_word, List.flatMap_assoc, WalkMap.wordImage]
      rfl
    rw [hcomp, filter_flatMap_eq (p := fun y => decide (y ∉ {z | z.1 ∈ A})) fun y hy => ?_,
      hfilter₁]
    · simp [ι]
    · refine List.filter_eq_nil_iff.2 fun z hz => ?_
      have hy' : y.1 ∈ A := by simpa using hy
      simpa using g.insertWord_mem_absorbed a hy' (fun k => y.2 (Or.inl k))
        (fun k => y.2 (Or.inr k)) z hz
  -- a letter off the absorbed darts in every image
  have hout : ∀ x, ∃ z ∈ (g.comp q).word x, z ∉ A := fun x => by
    obtain ⟨z, hz, hzA⟩ := g.exists_mem_insertWord_notMem a (hι x)
    have : z ∈ ((g.comp q).word x).filter (· ∉ A) := by
      rw [hword]
      exact List.mem_filter.2 ⟨hz, by simpa using hzA⟩
    exact ⟨z, (List.mem_filter.1 this).1, hzA⟩
  have hne : ∀ x, ∃ z ∈ (g.comp q).word x, ¬ G.OnEdge a z := fun x =>
    (hout x).imp fun z hz => ⟨hz.1, fun k => hz.2 (hedge z k)⟩
  have hval := (g.comp q).map_val_collapseEdge_word he hne
  obtain ⟨g', hg₁, hhom₁⟩ := hlift₁ K ((g.comp q).collapseEdge he hne) fun x => by
    obtain ⟨z, hz, hzA⟩ := hout x
    have hz' : z ∈ (((g.comp q).collapseEdge he hne).word x).map fun y => (y.1 : G.Dart) := by
      rw [hval]
      exact List.mem_filter.2 ⟨hz, decide_eq_true fun k => hzA (hedge z k)⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz'
    exact ⟨y, hy, hzA⟩
  have hg' : ∀ x, (g'.word x).map ι = ((g.comp q).word x).filter (· ∉ A) := fun x => by
    rw [show ι = Subtype.val ∘ ι₁ from rfl, ← List.map_map, hg₁,
      show ((g.comp q).word x).filter (fun y => decide (y ∉ A)) =
        (((g.comp q).word x).filter fun y => ¬ G.OnEdge a y).filter fun y => decide (y ∉ A) by
      rw [List.filter_filter]
      refine List.filter_congr fun y _ => ?_
      by_cases hy : y ∈ A
      · simp [hy]
      · simp [hy, show ¬ G.OnEdge a y from fun k => hy (hedge y k)],
      ← hval, List.filter_map]
    rfl
  refine ⟨K, g', ?_, ?_, ?_⟩
  · obtain ⟨Ψ, pb, hpw, hpb, P₀, hP₀, hh⟩ :=
      (FatMap.isRealised_iff q).1 (he.isRealised_collapseInsert.comp_map hreal₁)
    refine hg.of_intertwined ⟨P₀, hP₀, hh⟩ fun P F F' hP hF hF' => ?_
    obtain ⟨M, hM⟩ := (g.comp q).exists_isBlowUpSpaceMap
    obtain ⟨Q₀, hQ₀⟩ := (collapseInsert he).exists_isBlowUpSpaceMap
    obtain ⟨Q₁, hQ₁⟩ := q₁.exists_isBlowUpSpaceMap
    obtain ⟨P₁, hP₁⟩ := ((g.comp q).collapseEdge he hne).exists_isBlowUpSpaceMap
    have hPP : P.Homotopic (Q₀.comp Q₁) := hQ₁.homotopic_comp hQ₀ ⟨pb, hpw, hpb, hP⟩
    have h₁ : (P.comp F').Homotopic ((Q₀.comp Q₁).comp F') :=
      ContinuousMap.Homotopic.comp hPP (.refl F')
    have h₂ : ((Q₀.comp Q₁).comp F').Homotopic (Q₀.comp P₁) :=
      ContinuousMap.Homotopic.comp (.refl Q₀) (hhom₁ F' Q₁ P₁ hF' hQ₁ hP₁).symm
    exact ((h₁.trans h₂).trans
      (FatMap.IsBlowUpSpaceMap.homotopic_collapseEdge he hne hQ₀ hP₁ hM).symm).trans
      (FatMap.IsBlowUpSpaceMap.homotopic_comp ⟨pb, hpw, hpb, hP⟩ hF hM)
  · obtain ⟨z₀, -⟩ := hrange x₀ hx₀
    have : Nonempty K.Dart := ⟨z₀⟩
    refine g.growth_le_of_absorbing g' hinj htwo
      (fun x => ⟨fun k => hι x (k ▸ haA), fun k => hι x (k ▸ hτA)⟩) hwidth fun x e => ?_
    rw [← List.count_map_of_injective _ _ hinj, hg', hword]
    exact List.filter_sublist.count_le _
  · simp only [Nat.card_eq_fintype_card]
    exact Fintype.card_lt_of_injective_of_notMem ι hinj (b := a) fun ⟨x, hx⟩ => hι x (hx ▸ haA)

/-- **Normal representatives.** Unless the surface has a graph which is a tree or a single
unmarked loop, a class with a representative has one without unmarked vertices of valence one or
two which grows no faster and has no more darts. -/
theorem Represents.exists_normal {g : FatMap G G} (hg : Represents g f)
    (hS : ∀ G' : FatGraph, Nonempty (G'.blowUp.Thickening ≃ₜ S) →
      ¬ G'.IsContractible Set.univ ∧ ¬ (G'.marked = ∅ ∧ Nat.card G'.Dart = 2)) :
    ∃ (G' : FatGraph) (g' : FatMap G' G'), Represents g' f ∧ G'.IsNormal ∧
      g'.growth ≤ g.growth ∧ Nat.card G'.Dart ≤ Nat.card G.Dart := by
  induction hn : Nat.card G.Dart using Nat.strong_induction_on generalizing G with
  | _ n ih =>
    subst hn
    by_cases hN : G.IsNormal
    · exact ⟨G, g, hg, hN, le_rfl, le_rfl⟩
    simp only [IsNormal, not_forall, not_not] at hN
    obtain ⟨d, hd, hdd⟩ := hN
    obtain ⟨G₁, g₁, h₁, hgr, hlt⟩ := hg.exists_card_lt hS hd hdd
    obtain ⟨G', g', h', hN', hgr', hle⟩ := ih _ hlt h₁ rfl
    exact ⟨G', g', h', hN', hgr'.trans hgr, hle.trans hlt.le⟩

end FatGraph

end Surface

end
