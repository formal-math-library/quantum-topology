import Canon.Lemmas.Topology.Conical.Folds.Basic

/-!
# The sheets of an open mapping cylinder

Near a point of `X₀` off the walls an open mapping cylinder of `p` is parametrised by a cone on the
points of the fibre: its vertices lie in `X₀`, and the sheets leave them towards the points of the
fibre.  Such a parametrisation is an open embedding if its sheets are disjoint and open and if they
contain all points near `X₀`.

## Main results

* `Topology.Fold.IsOpenCylinder.isOpenEmbedding_of_sheets`: the topological statement.
* `Topology.Fold.IsOpenCylinder.isSheetChart`: the smooth charts.
-/

open Set Filter Topology
open scoped NNReal ContDiff

noncomputable section

namespace Topology

/-- The neighbourhoods of the cone point are given by the radius. -/
theorem OpenCone.nhds_apex {X : Type*} [TopologicalSpace X] [CompactSpace X] :
    𝓝 (apex : OpenCone X) = comap radius (𝓝 0) :=
  (continuous_radius.tendsto' _ _ radius_apex).le_comap.antisymm
    (tendsto_id'.1 (tendsto_nhds_apex tendsto_comap))

namespace Fold

/-- A map with a continuous inverse whose image is open in `S` takes neighbourhoods of a point to
neighbourhoods in `S`. -/
theorem map_nhds_eq_of_inverse {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    {g : Y → X} {D : Set X} {S : Set Y} (hD : IsOpen D) (hf : ContinuousOn f D)
    (hg : ContinuousOn g (f '' D)) (h : ∀ x ∈ D, g (f x) = x) (hS : ∃ O, IsOpen O ∧ S ∩ O = f '' D)
    {x : X} (hx : x ∈ D) : map f (𝓝 x) = 𝓝[S] (f x) := by
  obtain ⟨O, hO, hSO⟩ := hS
  have hfx : f x ∈ S ∩ O := hSO ▸ mem_image_of_mem f hx
  have hn : 𝓝[S] (f x) = 𝓝[f '' D] (f x) := by
    rw [← hSO, nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hfx.2))]
  refine hn ▸ le_antisymm (tendsto_nhdsWithin_iff.2 ⟨hf.continuousAt (hD.mem_nhds hx),
    mem_of_superset (hD.mem_nhds hx) fun y hy => mem_image_of_mem f hy⟩)
      (le_map_of_right_inverse (mba := g) ?_ ?_)
  · filter_upwards [self_mem_nhdsWithin]
    rintro _ ⟨y, hy, rfl⟩
    exact congrArg f (h y hy)
  · simpa only [ContinuousWithinAt, h x hx] using hg (f x) (mem_image_of_mem f hx)

variable {V V' T M : Type} [NormedAddCommGroup V] [NormedAddCommGroup V'] [TopologicalSpace T]
  [TopologicalSpace M] {X₀ : Set V'} {X₁ U A : Set V} {p : V → V'} {i₀ : X₀ → T}
  {i₁ : (X₁ ×ˢ Ioo (0 : ℝ) 1 : Set (V × ℝ)) → T}

/-- A parametrisation of an open mapping cylinder by a cone on finitely many points is an open
embedding if its sheets are disjoint and open, tend to `X₀` and contain all points near `X₀`. -/
theorem IsOpenCylinder.isOpenEmbedding_of_sheets (hT : IsOpenCylinder X₀ X₁ U p i₀ i₁) {k : ℕ}
    {ψ : M × OpenCone (Fin k) → T} {α : M → V'} {β : Fin k → M × ℝ → V × ℝ}
    (h₀ : ∀ q, ∃ h, ψ (q, OpenCone.apex) = i₀ ⟨α q, h⟩)
    (h₁ : ∀ j q (c : ℝ≥0), 0 < c → ∃ h, ψ (q, OpenCone.mk c j) = i₁ ⟨β j (q, c), h⟩)
    (hα : ∀ q, map α (𝓝 q) = 𝓝[X₀] (α q)) (hαi : Function.Injective α)
    (hβ : ∀ j z, 0 < z.2 → map (β j) (𝓝 z) = 𝓝[X₁ ×ˢ Ioo 0 1] (β j z))
    (hβi : ∀ i j z z', 0 < z.2 → 0 < z'.2 → β i z = β j z' → i = j ∧ z = z')
    (hU : ∀ j q, ∀ᶠ z in 𝓝[{z | 0 < z.2}] (q, (0 : ℝ)), (β j z).1 ∈ U)
    (hlim : ∀ j q, Tendsto (fun z => (p (β j z).1, (β j z).2)) (𝓝[{z | 0 < z.2}] (q, (0 : ℝ)))
      (𝓝 (α q, 0)))
    (hcov : ∀ q, ∀ N ∈ 𝓝 (q, (0 : ℝ)), ∃ O ∈ 𝓝 (α q), ∃ τ > 0, ∀ y ∈ U, ∀ t, p y ∈ O → 0 < t →
      t < τ → ∃ j, ∃ z ∈ N, 0 < z.2 ∧ β j z = (y, t)) :
    IsOpenEmbedding ψ := by
  have hψ (x) : map ψ (𝓝 x) = 𝓝 (ψ x) := by
    obtain ⟨q, x⟩ := x
    rcases OpenCone.eq_apex_or_eq_mk x with rfl | ⟨c, j, hc, rfl⟩
    · have hx : 𝓝 (q, (OpenCone.apex : OpenCone (Fin k))) =
          comap (fun x => (x.1, (OpenCone.radius x.2 : ℝ))) (𝓝 (q, 0)) := by
        rw [nhds_prod_eq, nhds_prod_eq, OpenCone.nhds_apex,
          show 𝓝 (0 : ℝ≥0) = comap (↑) (𝓝 (0 : ℝ)) from nhds_subtype_eq_comap, comap_comap]
        exact (congrArg (· ×ˢ _) comap_id.symm).trans prod_comap_comap_eq
      obtain ⟨hq, h⟩ := h₀ q
      rw [h]
      refine le_antisymm ((hT.hasBasis ⟨α q, hq⟩).tendsto_right_iff.2 fun O hO => ?_)
        (le_map_iff.2 fun N hN => ?_)
      · have h (j) := eventually_nhdsWithin_iff.1 ((hU j q).and
          ((hlim j q).eventually (prod_mem_nhds hO.1 (Iio_mem_nhds hO.2))))
        have hα : ∀ᶠ z : M × ℝ in 𝓝 (q, 0), α z.1 ∈ O.1 :=
          (Tendsto.comp ((hα q).trans_le nhdsWithin_le_nhds)
            (continuous_fst.tendsto' (q, (0 : ℝ)) q rfl)).eventually hO.1
        rw [hx]
        filter_upwards [(hα.and (eventually_all.2 h)).comap _]
        rintro ⟨q', x⟩ ⟨hq', hx⟩
        rcases OpenCone.eq_apex_or_eq_mk x with rfl | ⟨c, j, hc, rfl⟩
        · obtain ⟨h, h'⟩ := h₀ q'
          exact .inl ⟨_, hq', h'.symm⟩
        · obtain ⟨h, h'⟩ := h₁ j q' c hc
          exact .inr ⟨_, hx j hc, h'.symm⟩
      · obtain ⟨N', hN', hN⟩ := mem_comap.1 (hx ▸ hN)
        obtain ⟨O, hO, τ, hτ, h⟩ := hcov q N' hN'
        have hN'' : {q | (q, (0 : ℝ)) ∈ N'} ∈ 𝓝 q := (Continuous.prodMk_left 0).continuousAt hN'
        obtain ⟨O', hO', h'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
          (hα q ▸ image_mem_map (m := α) hN'')
        refine (hT.hasBasis ⟨α q, hq⟩).mem_iff.2
          ⟨(O ∩ O', τ), ⟨inter_mem hO hO', hτ⟩, union_subset ?_ ?_⟩
        · rintro _ ⟨y, hy, rfl⟩
          obtain ⟨q', hq', hy'⟩ := h' ⟨hy.2, y.2⟩
          obtain ⟨_, h₀⟩ := h₀ q'
          exact ⟨(q', OpenCone.apex), hN hq', h₀.trans (congrArg i₀ (Subtype.ext hy'))⟩
        · rintro _ ⟨⟨⟨y, t⟩, hyt⟩, hy, rfl⟩
          obtain ⟨j, ⟨q', c⟩, hz, hc, hβ⟩ := h y hy.1 t hy.2.1.1 hyt.2.1 hy.2.2
          obtain ⟨_, h''⟩ := h₁ j q' ⟨c, hc.le⟩ hc
          refine ⟨(q', OpenCone.mk ⟨c, hc.le⟩ j), hN hz, h''.trans ?_⟩
          exact congrArg i₁ (Subtype.ext hβ)
    · -- the sheet near `(q, c)`
      let f (z : M × ℝ) : M × OpenCone (Fin k) := (z.1, OpenCone.mk z.2.toNNReal j)
      have hf : map f (𝓝 (q, (c : ℝ))) = 𝓝 (q, OpenCone.mk c j) := by
        have hfc : f (q, c) = (q, OpenCone.mk c j) := by simp only [f, Real.toNNReal_coe]
        refine le_antisymm ?_ ?_
        · rw [← hfc]
          exact (continuous_fst.prodMk (OpenCone.continuous_mk.comp
            ((continuous_real_toNNReal.comp continuous_snd).prodMk continuous_const))).continuousAt
        · let g (x : M × OpenCone (Fin k)) : M × ℝ := (x.1, OpenCone.radius x.2)
          have hg : Continuous g := continuous_fst.prodMk
            (NNReal.continuous_coe.comp (OpenCone.continuous_radius.comp continuous_snd))
          refine le_map_of_right_inverse (mba := g) ?_ hg.continuousAt
          filter_upwards [((OpenCone.isOpen_sector (isOpen_discrete {j})).preimage
            continuous_snd).mem_nhds (show (q, OpenCone.mk c j) ∈ _ from ⟨c, j, hc, rfl, rfl⟩)]
          rintro ⟨q', _⟩ ⟨t, _, ht, rfl, rfl⟩
          simp only [f, g, Function.comp_apply, OpenCone.radius_mk, Real.toNNReal_coe, id_eq]
      let B (z : {z : M × ℝ | 0 < z.2}) : (X₁ ×ˢ Ioo (0 : ℝ) 1 : Set (V × ℝ)) :=
        ⟨β j z, (h₁ j z.1.1 ⟨z.1.2, z.2.le⟩ z.2).1⟩
      have hD : IsOpen {z : M × ℝ | 0 < z.2} := isOpen_lt continuous_const continuous_snd
      have hB (z) : map B (𝓝 z) = 𝓝 (B z) := by
        refine map_injective Subtype.val_injective ?_
        rw [map_nhds_subtype_val, ← hβ j z z.2, ← hD.isOpenEmbedding_subtypeVal.map_nhds_eq,
          map_map, map_map]
        rfl
      let z : {z : M × ℝ | 0 < z.2} := ⟨(q, c), hc⟩
      have hψ (z : {z : M × ℝ | 0 < z.2}) : ψ (f z) = i₁ (B z) := by
        obtain ⟨_, h⟩ := h₁ j z.1.1 z.1.2.toNNReal (Real.toNNReal_pos.2 z.2)
        refine h.trans (congrArg i₁ (Subtype.ext ?_))
        simp only [Real.coe_toNNReal _ z.2.le, B]
      have hz : f z = (q, OpenCone.mk c j) := by simp only [f, z, Real.toNNReal_coe]
      rw [← hf, show (q, (c : ℝ)) = z.1 from rfl, ← hD.isOpenEmbedding_subtypeVal.map_nhds_eq,
        map_map, map_map, show (ψ ∘ f) ∘ Subtype.val = i₁ ∘ B from funext hψ, ← map_map, hB,
        hT.isOpenEmbedding.map_nhds_eq, ← hψ, hz]
  refine .of_continuous_injective_isOpenMap (continuous_iff_continuousAt.2 fun x => (hψ x).le) ?_
    (isOpenMap_iff_nhds_le.2 fun x => (hψ x).ge)
  rintro ⟨q, x⟩ ⟨q', x'⟩ h
  rcases OpenCone.eq_apex_or_eq_mk x with rfl | ⟨c, j, hc, rfl⟩ <;>
    rcases OpenCone.eq_apex_or_eq_mk x' with rfl | ⟨c', j', hc', rfl⟩
  · obtain ⟨_, h'⟩ := h₀ q
    obtain ⟨_, h''⟩ := h₀ q'
    rw [h', h''] at h
    rw [hαi (congrArg Subtype.val (hT.injective h))]
  · obtain ⟨_, h'⟩ := h₀ q
    obtain ⟨_, h''⟩ := h₁ j' q' c' hc'
    rw [h', h''] at h
    exact absurd (mem_range_self _) (hT.range_eq.subset ⟨_, h⟩)
  · obtain ⟨_, h'⟩ := h₁ j q c hc
    obtain ⟨_, h''⟩ := h₀ q'
    rw [h', h''] at h
    exact absurd (mem_range_self _) (hT.range_eq.subset ⟨_, h.symm⟩)
  · obtain ⟨_, h'⟩ := h₁ j q c hc
    obtain ⟨_, h''⟩ := h₁ j' q' c' hc'
    rw [h', h''] at h
    obtain ⟨rfl, hz⟩ := hβi j j' (q, c) (q', c') hc hc'
      (congrArg Subtype.val (hT.isOpenEmbedding.injective h))
    exact Prod.ext (Prod.mk.inj hz).1 (congrArg (OpenCone.mk · j)
      (NNReal.coe_injective (Prod.mk.inj hz).2))

/-- A smooth parametrisation of an open mapping cylinder by a cone on finitely many points is a
sheet chart if its sheets are disjoint and open, miss the walls and contain all points near `X₀`. -/
theorem IsOpenCylinder.isSheetChart [NormedSpace ℝ V] [NormedSpace ℝ V']
    (hT : IsOpenCylinder X₀ X₁ U p i₀ i₁) (hp : ContinuousOn p U) {m k : ℕ}
    {ψ : EuclideanSpace ℝ (Fin m) × OpenCone (Fin k) → T} {a₀ : EuclideanSpace ℝ (Fin m) → V'}
    {v₀ : V' → EuclideanSpace ℝ (Fin m)} {a : Fin k → EuclideanSpace ℝ (Fin m) × ℝ → V}
    {b : Fin k → EuclideanSpace ℝ (Fin m) × ℝ → ℝ}
    {v : Fin k → V × ℝ → EuclideanSpace ℝ (Fin m) × ℝ} (ha₀ : ContDiff ℝ ∞ a₀)
    (hv₀ : ContDiffOn ℝ ∞ v₀ (range a₀)) (hO₀ : ∃ O, IsOpen O ∧ X₀ ∩ O = range a₀)
    (h₀ : ∀ q, v₀ (a₀ q) = q ∧ ∃ h, ψ (q, OpenCone.apex) = i₀ ⟨a₀ q, h⟩)
    (hab : ∀ j, ContDiffOn ℝ ∞ (a j) {z | 0 ≤ z.2} ∧ ContDiffOn ℝ ∞ (b j) {z | 0 ≤ z.2})
    (hv : ∀ j, ContDiffOn ℝ ∞ (v j) ((fun z => (a j z, z.2 * b j z)) '' {z | 0 < z.2}))
    (hO : ∀ j, ∃ O, IsOpen O ∧
      (X₁ ×ˢ Ioo 0 1) ∩ O = (fun z => (a j z, z.2 * b j z)) '' {z | 0 < z.2})
    (h₁ : ∀ j z, 0 < z.2 → v j (a j z, z.2 * b j z) = z ∧ a j z ∉ A ∧
      ∃ h, ψ (z.1, OpenCone.mk z.2.toNNReal j) = i₁ ⟨(a j z, z.2 * b j z), h⟩)
    (hU : ∀ j z, 0 ≤ z.2 → a j z ∈ U) (hb : ∀ j q, p (a j (q, 0)) = a₀ q ∧ 0 < b j (q, 0))
    (hne : ∀ i j z z', 0 ≤ z.2 → 0 ≤ z'.2 → a i z = a j z' → i = j)
    (hcov : ∀ q, ∀ N ∈ 𝓝 (q, (0 : ℝ)), ∃ O ∈ 𝓝 (a₀ q), ∃ τ > 0, ∀ y ∈ U, ∀ t, p y ∈ O → 0 < t →
      t < τ → ∃ j, ∃ z ∈ N, 0 < z.2 ∧ (a j z, z.2 * b j z) = (y, t)) :
    IsSheetChart U A i₀ i₁ ψ := by
  have hab' (j) : ContinuousOn (fun z => (a j z, z.2 * b j z)) {z | 0 ≤ z.2} :=
    (hab j).1.continuousOn.prodMk (continuousOn_snd.mul (hab j).2.continuousOn)
  refine ⟨hT.isOpenEmbedding_of_sheets (α := a₀) (β := fun j z => (a j z, z.2 * b j z))
    (fun q => (h₀ q).2) (fun j q c hc => ?_) (fun q => ?_)
      (Function.LeftInverse.injective fun q => (h₀ q).1) (fun j z hz => ?_)
        (fun i j z z' hz hz' h => ?_)
          (fun j q => eventually_nhdsWithin_of_forall fun z hz => hU j z (le_of_lt hz))
            (fun j q => ?_) hcov,
    ⟨a₀, v₀, ha₀, hv₀, h₀⟩, a, b, v, hab, fun j q => ⟨hU j _ le_rfl, (hb j q).2⟩,
      fun q i j h => hne i j _ _ le_rfl le_rfl h, hv, h₁⟩
  · simpa only [Real.toNNReal_coe] using (h₁ j (q, c) hc).2.2
  · rw [← image_univ] at hv₀ hO₀
    exact map_nhds_eq_of_inverse isOpen_univ ha₀.continuous.continuousOn hv₀.continuousOn
      (fun q _ => (h₀ q).1) hO₀ trivial
  · exact map_nhds_eq_of_inverse (isOpen_lt continuous_const continuous_snd)
      ((hab' j).mono fun z hz => le_of_lt hz) (hv j).continuousOn (fun z hz => (h₁ j z hz).1)
        (hO j) hz
  · obtain rfl := hne i j z z' hz.le hz'.le (congrArg Prod.fst h)
    exact ⟨rfl, (h₁ i z hz).1.symm.trans ((congrArg (v i) h).trans (h₁ i z' hz').1)⟩
  · have h : Tendsto (fun z => (p (a j z), z.2 * b j z)) (𝓝[{z | 0 ≤ z.2}] (q, 0))
        (𝓝 (p (a j (q, 0)), 0 * b j (q, 0))) :=
      ((hp.comp (hab j).1.continuousOn fun z hz => hU j z hz).prodMk
        (continuousOn_snd.mul (hab j).2.continuousOn)) (q, 0) (le_refl (0 : ℝ))
    rw [(hb j q).1, zero_mul] at h
    exact h.mono_left (nhdsWithin_mono _ fun z (hz : 0 < z.2) => hz.le)

end Fold

end Topology

end
