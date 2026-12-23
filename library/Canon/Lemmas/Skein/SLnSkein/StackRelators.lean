/-
Relations of SLn skein theory are carried along by stacking.
-/
import Canon.Lemmas.Skein.SLnCut.StackPosition
import Canon.Lemmas.Skein.SLnSkein.VertexCount
import Canon.Lemmas.Skein.StackRelations

/-!
# Stacking and the relators of stated `SLₙ` skein theory

Push the webs of a relator by an increasing change of height `g` and unite each of them with one
fixed web which has no point at a height in the range of `g`.  The pictures of the relator move
with the webs, and the fixed web has neither a point in the ball nor an end between those in a
half-ball, as the range of `g` is an interval.  So the result is again a relator, and stacking a
relator above or below a web gives a relator.

## Main statements

* `Skein.FramedWeb.mapDomain_mem_relators_of_isUnion`: the pushed relator is a relator.
* `Skein.FramedWeb.exists_isUnion_raised_lowered`: the stack of two webs moved apart.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

section Comp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*}
  [TopologicalSpace H''] {J'' : ModelWithCorners ℝ E'' H''} {P : Type*} [TopologicalSpace P]
  [ChartedSpace H'' P]

/-- The map on pairs of tangent vectors of a composite is the composite of the maps. -/
theorem tangentPairMap_comp {φ : M → N} {ψ : N → P} (hφ : MDifferentiable J J' φ)
    (hψ : MDifferentiable J' J'' ψ) :
    tangentPairMap (J := J) (J' := J'') (ψ ∘ φ) =
      tangentPairMap (J := J') (J' := J'') ψ ∘ tangentPairMap (J := J) (J' := J') φ := by
  funext x
  have h := mfderiv_comp x.1 (hψ (φ x.1)) (hφ x.1)
  exact tangentPair_ext rfl (DFunLike.congr_fun h x.2.1) (DFunLike.congr_fun h x.2.2)

end Comp

namespace FramedWeb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n : ℕ}

/-- The web `U` is the union of the webs `U₁` and `U₂`. -/
def IsUnion (U₁ U₂ U : FramedWeb I S n) : Prop :=
  U.frames = U₁.frames ∪ U₂.frames ∧ U.vertices = U₁.vertices ∪ U₂.vertices ∧
    ∀ k, U.states k = U₁.states k ∪ U₂.states k

omit [FiniteDimensional ℝ E] in
/-- The end points of a web are points of it. -/
theorem states_subset_carrier (W : FramedWeb I S n) (k : Fin n) : W.states k ⊆ W.carrier := by
  obtain ⟨nC, nE, c, e, s, -, hf, -, hs⟩ := W.exists_param
  rw [hs]
  rintro _ ⟨-, x, rfl, -⟩
  exact endFrame_mem_carrier hf x

omit [FiniteDimensional ℝ E] in
/-- A union of separated webs is a stack of any webs isotopic to them. -/
theorem IsUnion.isStack {W₁ W₂ U₁ U₂ U : FramedWeb I S n} (h : IsUnion U₁ U₂ U)
    (h₁ : W₁.Isotopic U₁) (h₂ : W₂.Isotopic U₂) (hpos : ∀ z ∈ U₁.carrier, 0 < z.2)
    (hneg : ∀ z ∈ U₂.carrier, z.2 < 0) : IsStack W₁ W₂ U :=
  ⟨U₁, U₂, h₁, h₂, hpos, hneg, h.1, h.2.1, h.2.2⟩

omit [FiniteDimensional ℝ E] in
/-- A stack of two webs is a stack of webs isotopic to them. -/
theorem IsStack.congr {W₁ W₂ W₁' W₂' W : FramedWeb I S n} (h : IsStack W₁ W₂ W)
    (h₁ : W₁'.Isotopic W₁) (h₂ : W₂'.Isotopic W₂) : IsStack W₁' W₂' W := by
  obtain ⟨U₁, U₂, k₁, k₂, rest⟩ := h
  exact ⟨U₁, U₂, .trans _ _ _ h₁ k₁, .trans _ _ _ h₂ k₂, rest⟩

/-- The web moved by the exponential function to positive heights. -/
def raised (W : FramedWeb I S n) : FramedWeb I S n :=
  W.mapHeight Real.exp Real.contDiff_exp deriv_exp_pos

/-- The web moved by `x ↦ -exp (-x)` to negative heights. -/
def lowered (W : FramedWeb I S n) : FramedWeb I S n :=
  W.mapHeight (fun x => -Real.exp (-x)) contDiff_neg_exp_neg.1 contDiff_neg_exp_neg.2

omit [FiniteDimensional ℝ E] in
/-- A raised web is at positive heights. -/
theorem pos_of_mem_carrier_raised {W : FramedWeb I S n} {z : S × ℝ} (hz : z ∈ W.raised.carrier) :
    0 < z.2 := by
  obtain ⟨x, hx⟩ := snd_mem_range_of_mem_carrier_mapHeight W _ _ hz
  exact hx ▸ Real.exp_pos x

omit [FiniteDimensional ℝ E] in
/-- A lowered web is at negative heights. -/
theorem neg_of_mem_carrier_lowered {W : FramedWeb I S n} {z : S × ℝ}
    (hz : z ∈ W.lowered.carrier) : z.2 < 0 := by
  obtain ⟨x, hx⟩ := snd_mem_range_of_mem_carrier_mapHeight W _ _ hz
  exact hx ▸ neg_neg_of_pos (Real.exp_pos _)

omit [FiniteDimensional ℝ E] in
/-- A raised web and a lowered one have a union, which is a stack of the two webs. -/
theorem exists_isUnion_raised_lowered (U V : FramedWeb I S n) :
    ∃ W, IsUnion U.raised V.lowered W ∧ IsStack U V W := by
  obtain ⟨W, hW⟩ : ∃ W, IsUnion U.raised V.lowered W :=
    exists_union (fun _ => pos_of_mem_carrier_raised) fun _ => neg_of_mem_carrier_lowered
  exact ⟨W, hW, hW.isStack (isotopic_mapHeight _ _ _) (isotopic_mapHeight _ _ _)
    (fun _ => pos_of_mem_carrier_raised) fun _ => neg_of_mem_carrier_lowered⟩

section Push

variable {o : Manifold.Orientation I S} {g : ℝ → ℝ} {hg : ContDiff ℝ ∞ g}
  {hpos : ∀ x, 0 < deriv g x} {V : FramedWeb I S n} {ι : Type*}

omit [FiniteDimensional ℝ E] in
/-- A web without heights in the range of `g` misses every set moved by `g`. -/
theorem disjoint_image_of_notMem_range (hV : ∀ z ∈ V.carrier, z.2 ∉ range g) (D : Set (S × ℝ))
    {z : S × ℝ} (hz : z ∈ V.carrier) : z ∉ Prod.map (id : S → S) g '' D := by
  rintro ⟨w, -, rfl⟩
  exact hV _ hz ⟨w.2, rfl⟩

/-- An injectively moved set united with one that misses the moved region, cut by this region. -/
theorem image_union_inter_of_disjoint {α β : Type*} {f : α → β} {F D : Set α} {G D' : Set β}
    (hD : f ⁻¹' D' = D) (hG : ∀ x ∈ G, x ∉ D') : (f '' F ∪ G) ∩ D' = f '' (F ∩ D) := by
  rw [union_inter_distrib_right, ← hD, image_inter_preimage,
    (disjoint_left.2 hG).inter_eq, union_empty]

/-- An injectively moved set united with one that misses the moved region, outside this
region. -/
theorem image_union_diff_of_disjoint {α β : Type*} {f : α → β} {F D : Set α} {G D' : Set β}
    (hD : f ⁻¹' D' = D) (hG : ∀ x ∈ G, x ∉ D') : (f '' F ∪ G) \ D' = f '' (F \ D) ∪ G := by
  rw [union_sdiff_distrib, ← hD, image_sdiff_preimage, (disjoint_left.2 hG).sdiff_eq_left]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The pairs over a moved region pull back to the pairs over the region. -/
theorem preimage_pairsOver_image (hinj : Function.Injective g) (D : Set (S × ℝ)) :
    (tangentPairMap (J := I.prod 𝓘(ℝ, ℝ)) (J' := I.prod 𝓘(ℝ, ℝ))
      (Prod.map (id : S → S) g)) ⁻¹' pairsOver (Prod.map (id : S → S) g '' D) = pairsOver D := by
  ext x
  exact (Function.injective_id.prodMap hinj).mem_set_image

omit [FiniteDimensional ℝ E] in
/-- A pushed web united with a web off the range of the change of height shows the pushed
picture. -/
theorem HasPicture.push {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {P : Type*} [TopologicalSpace P]
    [ChartedSpace H' P] {φ : P → S × ℝ} {B : Set P} {A : Set (TangentPair J P)} {Vx : Set P}
    {T : Fin n → Set P} {W W' : FramedWeb I S n} (h : W.HasPicture φ B A Vx T)
    (hφ : MDifferentiable J (I.prod 𝓘(ℝ, ℝ)) φ)
    (hV : ∀ z ∈ V.carrier, z.2 ∉ range g)
    (hW' : IsUnion (W.mapHeight g hg hpos) V W') :
    W'.HasPicture (Prod.map (id : S → S) g ∘ φ) B A Vx T := by
  obtain ⟨hf, hv, hs⟩ := h
  obtain ⟨hf', hv', hs'⟩ := hW'
  have hinj : Function.Injective g := (strictMono_of_deriv_pos hpos).injective
  have hd : MDifferentiable (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Prod.map (id : S → S) g) :=
    (contMDiff_id.prodMap hg.contMDiff).mdifferentiable (n := ∞) (by simp)
  have hpre : ∀ D : Set (S × ℝ), Prod.map (id : S → S) g ⁻¹' (Prod.map id g '' D) = D :=
    fun D => (Function.injective_id.prodMap hinj).preimage_image D
  refine ⟨?_, ?_, fun k => ?_⟩
  · rw [hf', image_comp]
    dsimp only [mapHeight]
    rw [image_union_inter_of_disjoint (preimage_pairsOver_image hinj _)
      fun x hx => disjoint_image_of_notMem_range hV _ (mem_image_of_mem Sigma.fst hx), hf,
      tangentPairMap_comp hφ hd, image_comp]
  · rw [hv', image_comp]
    dsimp only [mapHeight]
    rw [image_union_inter_of_disjoint (hpre _)
      fun x hx => disjoint_image_of_notMem_range hV _ (vertices_subset_carrier V hx), hv,
      image_comp]
  · rw [hs' k, image_comp]
    dsimp only [mapHeight]
    rw [image_union_inter_of_disjoint (hpre _)
      fun x hx => disjoint_image_of_notMem_range hV _ (states_subset_carrier V k hx), hs k,
      image_comp]

omit [FiniteDimensional ℝ E] in
/-- Pushed webs united with one web agree outside the pushed region. -/
theorem AgreeOutside.push {D : Set (S × ℝ)} {W₁ W₂ X₁ X₂ : FramedWeb I S n}
    (h : AgreeOutside D W₁ W₂) (hV : ∀ z ∈ V.carrier, z.2 ∉ range g)
    (h₁ : IsUnion (W₁.mapHeight g hg hpos) V X₁) (h₂ : IsUnion (W₂.mapHeight g hg hpos) V X₂) :
    AgreeOutside (Prod.map (id : S → S) g '' D) X₁ X₂ := by
  obtain ⟨hf, hv, hs⟩ := h
  have hinj : Function.Injective g := (strictMono_of_deriv_pos hpos).injective
  have hpre : ∀ D : Set (S × ℝ), Prod.map (id : S → S) g ⁻¹' (Prod.map id g '' D) = D :=
    fun D => (Function.injective_id.prodMap hinj).preimage_image D
  refine ⟨?_, ?_, fun k => ?_⟩
  · have hG : ∀ x ∈ V.frames, x ∉ pairsOver (Prod.map (id : S → S) g '' D) := fun x hx =>
      disjoint_image_of_notMem_range hV D (mem_image_of_mem Sigma.fst hx)
    rw [h₁.1, h₂.1]
    exact (image_union_diff_of_disjoint (preimage_pairsOver_image hinj D) hG).trans
      ((congrArg (fun F => _ '' F ∪ _) hf).trans
        (image_union_diff_of_disjoint (preimage_pairsOver_image hinj D) hG).symm)
  · have hG : ∀ x ∈ V.vertices, x ∉ Prod.map (id : S → S) g '' D := fun x hx =>
      disjoint_image_of_notMem_range hV D (vertices_subset_carrier V hx)
    rw [h₁.2.1, h₂.2.1]
    exact (image_union_diff_of_disjoint (hpre D) hG).trans
      ((congrArg (fun F => _ '' F ∪ _) hv).trans (image_union_diff_of_disjoint (hpre D) hG).symm)
  · have hG : ∀ x ∈ V.states k, x ∉ Prod.map (id : S → S) g '' D := fun x hx =>
      disjoint_image_of_notMem_range hV D (states_subset_carrier V k hx)
    rw [h₁.2.2, h₂.2.2]
    exact (image_union_diff_of_disjoint (hpre D) hG).trans
      ((congrArg (fun F => _ '' F ∪ _) (hs k)).trans
        (image_union_diff_of_disjoint (hpre D) hG).symm)

variable (hV : ∀ z ∈ V.carrier, z.2 ∉ range g) {Φ : FramedWeb I S n → FramedWeb I S n}
  (hΦ : ∀ W, IsUnion (W.mapHeight g hg hpos) V (Φ W))

include hV hΦ

/-- A move in a ball pushed and united with a web off the range of the change of height is a
move in the pushed ball. -/
theorem IsBallMove.push {W : ι → FramedWeb I S n}
    {A : ι → Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3)))}
    {Vx : ι → Set (EuclideanSpace ℝ (Fin 3))} (h : IsBallMove o W A Vx) :
    IsBallMove o (fun i => Φ (W i)) A Vx := by
  obtain ⟨φ, hφ, hP, hA⟩ := h
  refine ⟨Prod.map (id : S → S) g ∘ φ,
    hφ.prodMap_id hg hpos
      (thickenedOrientation_preserves_prodMap_id o (hg.differentiable (by simp)) hpos),
    fun i => (hP i).push (hφ.1.mdifferentiable (by simp)) hV (hΦ _), fun i j => ?_⟩
  rw [image_comp]
  exact (hA i j).push hV (hΦ _) (hΦ _)

omit [FiniteDimensional ℝ E] in
/-- A move at a wall pushed and united with a web off the range of the change of height is a
move in the pushed half-ball: the range being an interval, no end of the web comes between. -/
theorem IsWallMove.push {W : ι → FramedWeb I S n}
    {A : ι → Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ))}
    {Vx : ι → Set (EuclideanHalfSpace 2 × ℝ)}
    {T : ι → Fin n → Set (EuclideanHalfSpace 2 × ℝ)} (h : IsWallMove o W A Vx T) :
    IsWallMove o (fun i => Φ (W i)) A Vx T := by
  obtain ⟨ψ, f, hψ, hf, hP, hA, hN⟩ := h
  have hd : Differentiable ℝ g := hg.differentiable (by simp)
  have hfd : Differentiable ℝ f := hf.1.differentiable (by simp)
  have hcomp : Prod.map ψ (g ∘ f) = Prod.map (id : S → S) g ∘ Prod.map ψ f := rfl
  refine ⟨ψ, g ∘ f, hψ, ⟨hg.comp hf.1, fun x => ?_⟩, fun i => ?_, fun i j => ?_,
    fun i p hp hb hc q hq q' hq' => ?_⟩
  · rw [deriv_comp x (hd _) (hfd x)]
    exact mul_pos (hpos _) (hf.2 x)
  · rw [hcomp]
    exact (hP i).push ((hψ.1.prodMap hf.1.contMDiff).mdifferentiable (by simp)) hV (hΦ _)
  · rw [hcomp, image_comp]
    exact (hA i j).push hV (hΦ _) (hΦ _)
  · rw [mem_singleton_iff] at hq hq'
    subst hq hq'
    obtain ⟨⟨y, hy, rfl⟩, hnot⟩ := hp
    rw [(hΦ (W i)).1] at hy
    rcases hy with ⟨x, hx, rfl⟩ | hy
    · intro hI
      refine hN i x.1 ⟨mem_image_of_mem Sigma.fst hx, fun hxB => hnot ?_⟩ hb hc
        (ψ 0, f (-1)) rfl (ψ 0, f 1) rfl
        ⟨(strictMono_of_deriv_pos hpos).le_iff_le.1 hI.1,
          (strictMono_of_deriv_pos hpos).le_iff_le.1 hI.2⟩
      rw [hcomp, image_comp]
      exact mem_image_of_mem _ hxB
    · intro hI
      exact hV _ (mem_image_of_mem Sigma.fst hy)
        ((isPreconnected_range hg.continuous).ordConnected.out
          (mem_range_self _) (mem_range_self _) hI)

/-- Pushing an interior relator by a change of height and uniting its webs with one web off the
range of the change gives an interior relator. -/
theorem mapDomain_mem_interiorRelators_of_isUnion {R : Type*} [CommRing R] {p : Rˣ}
    {c : FramedWeb I S n →₀ R} (hc : c ∈ interiorRelators n o p) :
    c.mapDomain Φ ∈ interiorRelators n o p := by
  have key (W₀ : FramedWeb I S n) (W : Equiv.Perm (Fin n) → FramedWeb I S n) :
      (fun i : Option (Equiv.Perm (Fin n)) => Φ (i.elim W₀ W)) =
        fun i => i.elim (Φ W₀) fun j => Φ (W j) :=
    funext fun i => by cases i <;> rfl
  rcases hc with ((⟨W, hW, rfl⟩ | ⟨W, hW, rfl⟩) | ⟨W, hW, rfl⟩) | ⟨W₀, W, hW, rfl⟩
  · refine .inl (.inl (.inl ⟨fun i => Φ (W i), hW.push hV hΦ, ?_⟩))
    simp only [Finsupp.mapDomain_sub, Finsupp.mapDomain_single]
  · refine .inl (.inl (.inr ⟨fun i => Φ (W i), hW.push hV hΦ, ?_⟩))
    simp only [Finsupp.mapDomain_sub, Finsupp.mapDomain_single]
  · refine .inl (.inr ⟨fun i => Φ (W i), hW.push hV hΦ, ?_⟩)
    simp only [Finsupp.mapDomain_sub, Finsupp.mapDomain_single]
  · refine .inr ⟨Φ W₀, fun s => Φ (W s), key W₀ W ▸ hW.push hV hΦ, ?_⟩
    simp only [Finsupp.mapDomain_sub, Finsupp.mapDomain_single, Finsupp.mapDomain_finsetSum]

/-- Pushing a relator by a change of height and uniting its webs with one web off the range of
the change gives a relator. -/
theorem mapDomain_mem_relators_of_isUnion {R : Type*} [CommRing R] {v : Rˣ}
    {c : FramedWeb I S n →₀ R} (hc : c ∈ interiorRelators n o (v ^ 2) ∪ wallRelators n o v) :
    c.mapDomain Φ ∈ interiorRelators n o (v ^ 2) ∪ wallRelators n o v := by
  have key : ∀ {ι : Type} (W₀ : FramedWeb I S n) (W : ι → FramedWeb I S n),
      (fun i : Option ι => Φ (i.elim W₀ W)) =
        fun i => i.elim (Φ W₀) fun j => Φ (W j) :=
    fun W₀ W => funext fun i => by cases i <;> rfl
  rcases hc with hc | (((⟨b, W₀, W, hW, rfl⟩ | ⟨b, i, j, W, hW, rfl⟩) | ⟨b, W₀, W, hW, rfl⟩) |
      ⟨b, i, j, W, hW, rfl⟩)
  · exact .inl (mapDomain_mem_interiorRelators_of_isUnion hV hΦ hc)
  · refine .inr (.inl (.inl (.inl ⟨b, Φ W₀, fun s => Φ (W s),
      key W₀ W ▸ hW.push hV hΦ, ?_⟩)))
    simp only [Finsupp.mapDomain_sub, Finsupp.mapDomain_single, Finsupp.mapDomain_finsetSum]
  · refine .inr (.inl (.inl (.inr ⟨b, i, j, fun i => Φ (W i), hW.push hV hΦ, ?_⟩)))
    simp only [Finsupp.mapDomain_sub, Finsupp.mapDomain_single]
  · refine .inr (.inl (.inr ⟨b, Φ W₀, fun s => Φ (W s), key W₀ W ▸ hW.push hV hΦ, ?_⟩))
    simp only [Finsupp.mapDomain_sub, Finsupp.mapDomain_single, Finsupp.mapDomain_finsetSum]
  · refine .inr (.inr ⟨b, i, j, fun i => Φ (W i), hW.push hV hΦ, ?_⟩)
    simp only [Finsupp.mapDomain_sub, Finsupp.mapDomain_single]

end Push

end FramedWeb

end Skein
