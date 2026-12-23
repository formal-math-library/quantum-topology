import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveSides
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandNormalForm
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Height
import Canon.Other.Proofs.Lemmas.Topology.WallCover

/-!
# The cores of bands as walls

Disjoint cores of bands are walls whose chosen sides are those of positive height. A function
which is locally constant off a core has one value on each side of it, so labels may be carried
from one choice of bands to another and across a change of the function.

## Main definitions

* `Canon.bandWalls`: the walls of a family of bands.

## Main results

* `Canon.bandWalls_hasPotential_comp_iff`: naturality;
* `Canon.exists_bandWalls_transfer`: the change of bands and labels.
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- The cores of bands as walls, the sides of positive height chosen. -/
def bandWalls [T2Space F] {ι : Type*} {e : ι → ℝ × ℝ → F} (he : ∀ i, IsAnnularBand (𝓡 2) (e i))
    (hd : Pairwise fun i j => Disjoint ((he i).parallel 0).range ((he j).parallel 0).range) :
    WallSystem ι F where
  wall i := ((he i).parallel 0).range
  pos i := e i '' (univ ×ˢ Ioi 0)
  nbhd i := range (e i)
  isClosed_wall i := ((he i).parallel 0).isCompact_range.isClosed
  disjoint_wall := hd
  isOpen_pos i := (he i).isLocalDiffeomorph.isOpenMap _ (isOpen_univ.prod isOpen_Ioi)
  disjoint_pos i := subset_compl_iff_disjoint_left.1
    ((he i).image_prod_subset_compl (γ := (he i).parallel 0) (fun _ => rfl) self_notMem_Ioi)
  isOpen_nbhd i := (he i).isOpen_range
  wall_subset i := range_subset_iff.2 fun t => ⟨(t, 0), rfl⟩
  isOpen_neg i := by
    have h : range (e i) \ (((he i).parallel 0).range ∪ e i '' (univ ×ˢ Ioi 0)) =
        e i '' (univ ×ˢ Iio 0) := by
      ext x
      constructor
      · rintro ⟨hx, hx'⟩
        rcases IsAnnularBand.range_subset_sides (γ := (he i).parallel 0) (fun _ => rfl) hx with
          (h | h) | h
        exacts [(hx' (.inr h)).elim, (hx' (.inl h)).elim, h]
      · rintro ⟨q, ⟨-, hq⟩, rfl⟩
        refine ⟨mem_range_self q, fun h => ?_⟩
        rw [IsAnnularBand.range_core (γ := (he i).parallel 0) (e := e i) (fun _ => rfl)] at h
        rcases h with h | h <;>
          simp only [(he i).apply_mem_image_prod_iff, mem_singleton_iff, mem_Ioi] at h <;>
          linarith [mem_Iio.1 hq]
    exact h ▸ (he i).isLocalDiffeomorph.isOpenMap _ (isOpen_univ.prod isOpen_Iio)

/-- Thin bands lie in any neighbourhood of the core. -/
theorem IsAnnularBand.exists_image_prod_subset {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e)
    {V : Set F} (hV : IsOpen V) (hcore : ∀ t, e (t, 0) ∈ V) :
    ∃ δ > 0, e '' (univ ×ˢ Ioo (-δ) δ) ⊆ V := by
  obtain ⟨A, B, -, hB, hA, h0, hAB⟩ := generalized_tube_lemma (s := Icc (0 : ℝ) 1)
    isCompact_Icc (t := ({0} : Set ℝ)) isCompact_singleton
    (hV.preimage he.contMDiff.continuous)
    (fun z hz => show e z ∈ V by obtain ⟨z₁, z₂⟩ := z; obtain rfl : z₂ = 0 := hz.2; exact hcore z₁)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hB 0 (h0 rfl)
  refine ⟨δ, hδ, ?_⟩
  rintro _ ⟨⟨t, u⟩, ⟨-, hu⟩, rfl⟩
  have h := hAB (show (Int.fract t, u) ∈ A ×ˢ B from
    ⟨hA ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
      hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact hu)⟩)
  have hper : Periodic (fun v => e (v, u)) 1 := fun v => he.periodic v u
  convert show e (Int.fract t, u) ∈ V from h using 1
  rw [Int.fract, show t - (⌊t⌋ : ℝ) = t - ⌊t⌋ * 1 from (mul_one (⌊t⌋ : ℝ)).symm ▸ rfl]
  exact (hper.sub_int_mul_eq ⌊t⌋).symm

/-- A function locally constant off the core of a band has one value near it on each side. -/
theorem IsAnnularBand.exists_side_values {G : Type*} {e : ℝ × ℝ → F}
    (he : IsAnnularBand (𝓡 2) e) {V : Set F} (hV : IsOpen V) (hcore : ∀ t, e (t, 0) ∈ V)
    {u : F → G} (hu : ∀ x ∈ V, x ∉ (he.parallel 0).range → ∀ᶠ x' in 𝓝 x, u x' = u x) :
    ∃ U D, ∀ x ∈ (he.parallel 0).range, ∀ᶠ x' in 𝓝 x,
      (x' ∈ e '' (univ ×ˢ Ioi 0) → u x' = U) ∧
        (x' ∉ e '' (univ ×ˢ Ioi 0) → x' ∉ (he.parallel 0).range → u x' = D) := by
  obtain ⟨δ, hδ, hsub⟩ := he.exists_image_prod_subset hV hcore
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have hconst : ∀ {S : Set ℝ}, IsConnected S → S ⊆ Ioo (-δ) δ → (0 : ℝ) ∉ S → ∀ s ∈ S,
      ∀ x ∈ e '' (univ ×ˢ S), u x = u (e (0, s)) := fun {S} hS hSδ h0 s hs x hx => by
    refine (he.isConnected_image_prod hS).isPreconnected.constant (fun y hy => ?_) hx
      ⟨(0, s), ⟨trivial, hs⟩, rfl⟩
    exact ((continuousAt_const (y := u y)).congr ((hu y
      (hsub (image_mono (prod_mono subset_rfl hSδ) hy))
      ((he.image_prod_subset_compl (γ := he.parallel 0) (fun _ => rfl) h0) hy)).mono
        fun _ e => e.symm)).continuousWithinAt
  refine ⟨u (e (0, δ / 2)), u (e (0, -(δ / 2))), fun x hx => ?_⟩
  obtain ⟨t, rfl⟩ := hx
  filter_upwards [(he.isLocalDiffeomorph.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)).mem_nhds
    (⟨(t, 0), ⟨trivial, neg_lt_zero.2 hδ, hδ⟩, rfl⟩ :
      he.parallel 0 t ∈ e '' (univ ×ˢ Ioo (-δ) δ))] with x' hx'
  obtain ⟨q, ⟨-, hq⟩, rfl⟩ := hx'
  constructor
  · intro h
    rw [he.apply_mem_image_prod_iff] at h
    exact hconst (isConnected_Ioo hδ) (Ioo_subset_Ioo (by linarith) le_rfl) (by simp) _
      (by constructor <;> linarith) _ ⟨q, ⟨trivial, h, hq.2⟩, rfl⟩
  · intro h h'
    rw [he.apply_mem_image_prod_iff, mem_Ioi, not_lt] at h
    have hne : q.2 ≠ 0 := fun e0 => h' ⟨q.1, by rw [← e0]; rfl⟩
    exact hconst (isConnected_Ioo (by linarith : -δ < 0)) (Ioo_subset_Ioo le_rfl hδ.le) (by simp) _
      (by constructor <;> linarith) _ ⟨q, ⟨trivial, hq.1, lt_of_le_of_ne h hne⟩, rfl⟩

/-- The sides of two bands with one core agree or are exchanged. -/
theorem IsAnnularBand.pos_iff_or_flip {e e' : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e)
    (he' : IsAnnularBand (𝓡 2) e') (h : (he'.parallel 0).range = (he.parallel 0).range) :
    (∀ x ∈ (he.parallel 0).range, ∀ᶠ x' in 𝓝 x,
      (x' ∈ e' '' (univ ×ˢ Ioi 0) ↔ x' ∈ e '' (univ ×ˢ Ioi 0))) ∨
    ∀ x ∈ (he.parallel 0).range, ∀ᶠ x' in 𝓝 x, x' ∉ (he.parallel 0).range →
      (x' ∈ e' '' (univ ×ˢ Ioi 0) ↔ x' ∉ e '' (univ ×ˢ Ioi 0)) := by
  classical
  have hc' : ∀ t, e (t, 0) ∈ range e' := fun t => by
    obtain ⟨t', ht'⟩ : e (t, 0) ∈ (he'.parallel 0).range := h ▸ ⟨t, rfl⟩
    exact ⟨(t', 0), ht'⟩
  obtain ⟨U, D, hUD⟩ := he.exists_side_values he'.isOpen_range hc'
    (u := fun x => decide (x ∈ e' '' (univ ×ˢ Ioi 0))) fun x hx hx0 => by
      rw [← h] at hx0
      rcases IsAnnularBand.range_subset_sides (γ := he'.parallel 0) (fun _ => rfl) hx with
        (hp | hp) | hp
      · filter_upwards [(he'.isLocalDiffeomorph.isOpenMap _
          (isOpen_univ.prod isOpen_Ioi)).mem_nhds hp] with x' hx'
        rw [decide_eq_true hx', decide_eq_true hp]
      · exact absurd hp hx0
      · have key : ∀ y ∈ e' '' (univ ×ˢ Iio 0), y ∉ e' '' (univ ×ˢ Ioi 0) := by
          rintro _ ⟨q, ⟨-, hq⟩, rfl⟩ hy
          rw [he'.apply_mem_image_prod_iff] at hy
          exact lt_asymm (mem_Iio.1 hq) hy
        filter_upwards [(he'.isLocalDiffeomorph.isOpenMap _
          (isOpen_univ.prod isOpen_Iio)).mem_nhds hp] with x' hx'
        rw [decide_eq_false (key x' hx'), decide_eq_false (key x hp)]
  have hUDne : U ≠ D := fun hEq => by
    obtain ⟨W, hWsub, hW, hxW⟩ := mem_nhds_iff.1 (hUD (he.parallel 0 0) ⟨0, rfl⟩)
    have hmem : ∀ S : Set ℝ, (0 : ℝ) ∈ closure S → (0 : ℝ) ∉ S →
        ∃ y ∈ W, y ∈ e' '' (univ ×ˢ S) ∧ y ∉ (he.parallel 0).range := fun S hS hS0 => by
      obtain ⟨y, hyW, hy⟩ := mem_closure_iff.1
        (IsAnnularBand.range_core_subset_closure (γ := he'.parallel 0) he' (fun _ => rfl) hS
          (h.symm ▸ ⟨0, rfl⟩ : he.parallel 0 0 ∈ (he'.parallel 0).range)) W hW hxW
      exact ⟨y, hyW, hy, h ▸ (he'.image_prod_subset_compl (γ := he'.parallel 0) (fun _ => rfl)
        hS0) hy⟩
    obtain ⟨y, hyW, hy, hy0⟩ := hmem (Ioi 0) (by simp) (by simp)
    obtain ⟨z, hzW, hz, hz0⟩ := hmem (Iio 0) (by simp) (by simp)
    have hz' : z ∉ e' '' (univ ×ˢ Ioi 0) := by
      obtain ⟨q, ⟨-, hq⟩, rfl⟩ := hz
      rw [he'.apply_mem_image_prod_iff]
      exact lt_asymm (mem_Iio.1 hq)
    have hval : ∀ v ∈ W, v ∉ (he.parallel 0).range →
        decide (v ∈ e' '' (univ ×ˢ Ioi 0)) = U := fun v hv hv0 => by
      by_cases hvp : v ∈ e '' (univ ×ˢ Ioi 0)
      · exact (hWsub hv).1 hvp
      · exact ((hWsub hv).2 hvp hv0).trans hEq.symm
    exact hz' (of_decide_eq_true ((hval z hzW hz0).trans
      ((hval y hyW hy0).symm.trans (decide_eq_true hy))))
  have hcore : ∀ x ∈ (he.parallel 0).range, ∀ {S : Set ℝ}, (0 : ℝ) ∉ S →
      x ∉ e '' (univ ×ˢ S) ∧ x ∉ e' '' (univ ×ˢ S) := fun x hx S hS =>
    ⟨fun hm => he.image_prod_subset_compl (γ := he.parallel 0) (fun _ => rfl) hS hm hx,
      fun hm => he'.image_prod_subset_compl (γ := he'.parallel 0) (fun _ => rfl) hS hm (h ▸ hx)⟩
  cases U <;> cases D
  · exact absurd rfl hUDne
  · refine .inr fun x hx => (hUD x hx).mono fun x' ⟨h1, h2⟩ h0 => ?_
    constructor
    · exact fun hp hp' => by simpa [hp] using h1 hp'
    · exact fun hp => of_decide_eq_true (h2 hp h0)
  · refine .inl fun x hx => (hUD x hx).mono fun x' ⟨h1, h2⟩ => ?_
    constructor
    · intro hp
      by_contra hp'
      by_cases h0 : x' ∈ (he.parallel 0).range
      · exact (hcore x' h0 self_notMem_Ioi).2 hp
      · simpa [hp] using h2 hp' h0
    · exact fun hp => of_decide_eq_true (h1 hp)
  · exact absurd rfl hUDne

variable [T2Space F] {ι : Type*} {G : Type*} [Group G]
  {e : ι → ℝ × ℝ → F} {he : ∀ i, IsAnnularBand (𝓡 2) (e i)}
  {hd : Pairwise fun i j => Disjoint ((he i).parallel 0).range ((he j).parallel 0).range}
  {e' : ι → ℝ × ℝ → F} {he' : ∀ i, IsAnnularBand (𝓡 2) (e' i)}
  {hd' : Pairwise fun i j => Disjoint ((he' i).parallel 0).range ((he' j).parallel 0).range}

/-- Potentials for bands carried by a diffeomorphism are those for the bands. -/
theorem bandWalls_hasPotential_comp_iff {Z : Type*} [TopologicalSpace Z] {a : ι → G} {f : Z → F}
    (hf : Continuous f) (ψ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) (h : ∀ i, e' i = ψ ∘ e i) :
    (bandWalls he' hd').HasPotential a (ψ ∘ f) ↔ (bandWalls he hd).HasPotential a f := by
  have hwall : ∀ i y, y ∈ (bandWalls he hd).wall i ↔ ψ y ∈ (bandWalls he' hd').wall i := by
    intro i y
    show y ∈ range (fun t => e i (t, 0)) ↔ ψ y ∈ range (fun t => e' i (t, 0))
    simp [mem_range, h]
  have hpos : ∀ i, ∀ y ∈ (bandWalls he hd).wall i, ∀ᶠ y' in 𝓝 y,
      (y' ∈ (bandWalls he hd).pos i ↔ ψ y' ∈ (bandWalls he' hd').pos i) := fun i y _ =>
    Eventually.of_forall fun y' => by
      show y' ∈ e i '' _ ↔ ψ y' ∈ e' i '' _
      rw [h, image_comp]
      exact (Function.Injective.mem_set_image ψ.injective).symm
  exact ⟨fun ⟨s, hs⟩ => ⟨s, hs.of_comp hwall hpos hf⟩, fun ⟨s, hs⟩ => ⟨s, hs.to_comp hwall hpos hf⟩⟩

/-- Two families of bands with the same cores and a function locally constant off the cores:
labels for the second family come from labels for the first, the label being one where the bands
agree and the function makes up for the label of the second. -/
theorem exists_bandWalls_transfer [Finite ι]
    (h : ∀ i, ((he' i).parallel 0).range = ((he i).parallel 0).range) (b : ι → G) {u : F → G}
    (hu : ∀ x, (∀ i, x ∉ ((he i).parallel 0).range) → ∀ᶠ x' in 𝓝 x, u x' = u x) :
    ∃ a : ι → G,
      (∀ i, e i = e' i → (∀ x ∈ ((he i).parallel 0).range, ∀ᶠ x' in 𝓝 x,
        (x' ∈ e i '' (univ ×ˢ Ioi 0) → u x' = 1) ∧
          (x' ∉ e i '' (univ ×ˢ Ioi 0) → x' ∉ ((he i).parallel 0).range → u x' = b i)) → a i = 1) ∧
      ∀ {Z : Type} [TopologicalSpace Z] {f : Z → F}, Continuous f →
        (bandWalls he hd).HasPotential a f → (bandWalls he' hd').HasPotential b f := by
  classical
  have key : ∀ i, ∃ α d : G, (e i = e' i → (∀ x ∈ ((he i).parallel 0).range, ∀ᶠ x' in 𝓝 x,
      (x' ∈ e i '' (univ ×ˢ Ioi 0) → u x' = 1) ∧
        (x' ∉ e i '' (univ ×ˢ Ioi 0) → x' ∉ ((he i).parallel 0).range → u x' = b i)) → α = 1) ∧
      ∀ x ∈ ((he i).parallel 0).range, ∀ᶠ x' in 𝓝 x, x' ∉ ((he i).parallel 0).range →
        ((bandWalls he hd).jump (fun _ => α) i x')⁻¹ * u x' *
          (bandWalls he' hd').jump b i x' = d := by
    intro i
    set w : WallSystem ι F := bandWalls he hd
    set w' := bandWalls he' hd'
    have jin : ∀ {α : G} {x'}, x' ∈ e i '' (univ ×ˢ Ioi 0) → w.jump (fun _ => α) i x' = α :=
      fun hx => w.jump_of_mem _ hx
    have jout : ∀ {α : G} {x'}, x' ∉ e i '' (univ ×ˢ Ioi 0) → w.jump (fun _ => α) i x' = (1 : G) :=
      fun hx => w.jump_of_notMem _ hx
    have jin' : ∀ {x'}, x' ∈ e' i '' (univ ×ˢ Ioi 0) → w'.jump b i x' = b i :=
      fun hx => w'.jump_of_mem _ hx
    have jout' : ∀ {x'}, x' ∉ e' i '' (univ ×ˢ Ioi 0) → w'.jump b i x' = 1 :=
      fun hx => w'.jump_of_notMem _ hx
    by_cases hk : e i = e' i ∧ ∀ x ∈ ((he i).parallel 0).range, ∀ᶠ x' in 𝓝 x,
      (x' ∈ e i '' (univ ×ˢ Ioi 0) → u x' = 1) ∧
        (x' ∉ e i '' (univ ×ˢ Ioi 0) → x' ∉ ((he i).parallel 0).range → u x' = b i)
    · refine ⟨1, b i, fun _ _ => rfl, fun x hx => (hk.2 x hx).mono fun x' ⟨h1, h2⟩ h0 => ?_⟩
      by_cases hp : x' ∈ e i '' (univ ×ˢ Ioi 0)
      · rw [jin hp, jin' (hk.1 ▸ hp), h1 hp, inv_one, one_mul, one_mul]
      · rw [jout hp, jout' (hk.1 ▸ hp), h2 hp h0, inv_one, one_mul, mul_one]
    obtain ⟨U, D, hUD⟩ := (he i).exists_side_values
      (V := (⋃ j ∈ ({i}ᶜ : Set ι), ((he j).parallel 0).range)ᶜ)
      ((toFinite _).isClosed_biUnion fun j _ =>
        ((he j).parallel 0).isCompact_range.isClosed).isOpen_compl
      (fun t hm => by
        obtain ⟨j, hj, hm⟩ := mem_iUnion₂.1 hm
        exact disjoint_left.1 (hd hj) hm ⟨t, rfl⟩)
      (u := u) fun x hx hx0 => hu x fun j hj => by
        rcases eq_or_ne j i with rfl | hji
        exacts [hx0 hj, hx (mem_iUnion₂.2 ⟨j, hji, hj⟩)]
    rcases (he i).pos_iff_or_flip (he' i) (h i) with hf | hf
    · refine ⟨U * b i * D⁻¹, D, fun h1 h2 => absurd ⟨h1, h2⟩ hk, fun x hx =>
        ((hUD x hx).and (hf x hx)).mono fun x' ⟨⟨h1, h2⟩, hiff⟩ h0 => ?_⟩
      by_cases hp : x' ∈ e i '' (univ ×ˢ Ioi 0)
      · rw [jin hp, jin' (hiff.2 hp), h1 hp]
        group
      · rw [jout hp, jout' (fun hh => hp (hiff.1 hh)), h2 hp h0]
        group
    · refine ⟨U * (D * b i)⁻¹, D * b i, fun h1 h2 => absurd ⟨h1, h2⟩ hk, fun x hx =>
        ((hUD x hx).and (hf x hx)).mono fun x' ⟨⟨h1, h2⟩, hiff⟩ h0 => ?_⟩
      by_cases hp : x' ∈ e i '' (univ ×ˢ Ioi 0)
      · rw [jin hp, jout' (fun hh => (hiff h0).1 hh hp), h1 hp]
        group
      · rw [jout hp, jin' ((hiff h0).2 hp), h2 hp h0]
        group
  choose α d hα hd₀ using key
  refine ⟨α, hα, fun {Z} _ {f} hfc hp => ?_⟩
  obtain ⟨s, hs⟩ := hp
  let v : F → G := fun x =>
    if hx : ∃ i, x ∈ ((he i).parallel 0).range then d hx.choose else u x
  have hv₁ : ∀ i x, x ∈ ((he i).parallel 0).range → v x = d i := fun i x hx => by
    have hex : ∃ j, x ∈ ((he j).parallel 0).range := ⟨i, hx⟩
    rw [show v x = d hex.choose from dif_pos hex]
    congr 1
    by_contra hne
    exact disjoint_left.1 (hd hne) hex.choose_spec hx
  have hv₀ : ∀ x, (∀ i, x ∉ ((he i).parallel 0).range) → v x = u x := fun x hx =>
    dif_neg fun ⟨i, hi⟩ => hx i hi
  have hoff : ∀ x, (∀ i, x ∉ ((he i).parallel 0).range) →
      ∀ᶠ x' in 𝓝 x, ∀ i, x' ∉ ((he i).parallel 0).range := fun x hx =>
    eventually_all.2 fun i =>
      ((he i).parallel 0).isCompact_range.isClosed.isOpen_compl.mem_nhds (hx i)
  refine ⟨_, hs.transfer (w' := bandWalls he' hd') h (u := v) (fun x hx => ?_) (fun i x hx => ?_)
    hfc⟩
  · filter_upwards [hoff x hx, hu x hx] with x' h1 h2
    rw [hv₀ x' h1, hv₀ x hx, h2]
  · rw [hv₁ i x hx]
    have hothers : ∀ᶠ x' in 𝓝 x, ∀ j, j ≠ i → x' ∉ ((he j).parallel 0).range :=
      eventually_all.2 fun j => by
        by_cases hji : j = i
        · exact Eventually.of_forall fun _ hne => absurd hji hne
        · filter_upwards [((he j).parallel 0).isCompact_range.isClosed.isOpen_compl.mem_nhds
            (disjoint_right.1 (hd hji) hx)] with x' hx' _
          exact hx'
    filter_upwards [hd₀ i x hx, hothers] with x' h1 h2
    by_cases h0 : x' ∈ ((he i).parallel 0).range
    · rw [(bandWalls he hd).jump_of_mem_wall α (show x' ∈ (bandWalls he hd).wall i from h0),
        (bandWalls he' hd').jump_of_mem_wall b
          (show x' ∈ ((he' i).parallel 0).range by rw [h i]; exact h0), hv₁ i x' h0, inv_one,
        one_mul, mul_one]
    · rw [hv₀ x' fun j => if hji : j = i then hji ▸ h0 else h2 j hji]
      exact h1 h0

end Canon
