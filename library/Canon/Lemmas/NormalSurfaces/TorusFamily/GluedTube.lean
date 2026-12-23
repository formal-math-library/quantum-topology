/-
Gluing two half tubes along their edge.
-/
import Canon.Lemmas.NormalSurfaces.TorusFamily.HalfTube
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# The tube across a common part of two fibred parts

A 3-manifold is covered by two closed parts with Seifert fibrations, which meet in parts of the
boundary of each on which the fibres agree. Across a common fibre the two parts form one tube of
type `(0, 1)`.

Route: the first half tube is shrunk until its edge lies in the second; the second takes the
coordinates of the first on the edge, extended constantly in the normal direction; the two half
tubes then fold into one open tube.

## Main results

* `NormalSurfaces.TorusFamily.mem_of_rel_of_nhdsWithin_boundary`: fibres through the common part
  stay in it.
* `NormalSurfaces.TorusFamily.exists_gluedTube`: the tube across the common part.
-/

noncomputable section

open Set Topology Metric Filter Manifold3

namespace NormalSurfaces.TorusFamily

/-- The point `s + i |t|` of the closed upper half plane. -/
private def fold (z : ℂ) : {z : ℂ // 0 ≤ z.im} :=
  ⟨⟨z.re, |z.im|⟩, abs_nonneg _⟩

private theorem continuous_fold : Continuous fold :=
  (Complex.equivRealProdCLM.symm.continuous.comp
    (Complex.continuous_re.prodMk Complex.continuous_im.abs)).subtype_mk _

private theorem fold_coe (w : {z : ℂ // 0 ≤ z.im}) : fold w = w :=
  Subtype.ext (Complex.ext rfl (abs_of_nonneg w.2))

/-- The half plane times the circle as the line times the circle times the half line. -/
private def halfSplit : {z : ℂ // 0 ≤ z.im} × Circle ≃ₜ (ℝ × Circle) × {r : ℝ // 0 ≤ r} where
  toFun b := ((b.1.1.re, b.2), ⟨b.1.1.im, b.1.2⟩)
  invFun c := (⟨⟨c.1.1, c.2.1⟩, c.2.2⟩, c.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := (Continuous.subtype_mk (Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_fst.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))) _).prodMk
    (continuous_snd.comp continuous_fst)

/-- A continuous injective real function is an open embedding. -/
private theorem isOpenEmbedding_of_injective_real {g : ℝ → ℝ} (hc : Continuous g)
    (hi : Function.Injective g) : IsOpenEmbedding g := by
  refine .of_continuous_injective_isOpenMap hc hi fun V hV => isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hV s hs
  have key : ∀ f : ℝ → ℝ, Continuous f → StrictMono f → f '' V ∈ 𝓝 (f s) := by
    intro f hf hm
    refine mem_of_superset (Ioo_mem_nhds (hm (by linarith : s - r / 2 < s))
      (hm (by linarith : s < s + r / 2))) fun y hy => ?_
    obtain ⟨u, hu, rfl⟩ := intermediate_value_Ioo (by linarith) hf.continuousOn hy
    refine ⟨u, hrV ?_, rfl⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  rcases hc.strictMono_of_inj hi with h | h
  · exact key g hc h
  · have h1 := key (fun t => -g t) hc.neg fun a b hab => neg_lt_neg (h hab)
    have h2 : g '' V = Neg.neg '' ((fun t => -g t) '' V) := by
      rw [image_image]
      simp
    rw [h2]
    have h3 := (Homeomorph.neg ℝ).isOpenMap.image_mem_nhds h1
    simpa using h3

variable {Y : Type*} [TopologicalSpace Y] {A B : Set Y}

/-- The fibres of a part through points of the common part lie in the common part, where that is
a relatively open part of the boundary. -/
theorem mem_of_rel_of_nhdsWithin_boundary (S : SeifertFibration A) (hB : IsClosed B)
    (hbd : ∀ x : A, (x : Y) ∈ B →
      x ∈ TopManifold.boundary 3 A ∧ Subtype.val ⁻¹' B ∈ 𝓝[TopManifold.boundary 3 A] x)
    {x y : A} (hx : (x : Y) ∈ B) (hxy : S.fibres x y) : (y : Y) ∈ B := by
  have hsub : {z | S.fibres z x} ⊆ TopManifold.boundary 3 A := fun z (hz : S.fibres.r z x) =>
    S.mem_boundary_of_rel (hbd x hx).1 hz
  have hev : ∀ z : A, (z : Y) ∈ B → z ∈ interior
      (Subtype.val ⁻¹' B ∪ (TopManifold.boundary 3 A)ᶜ) := fun z hz => by
    rw [mem_interior_iff_mem_nhds]
    obtain ⟨U, hU, hUB⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hbd z hz).2
    refine mem_of_superset hU fun w hw => ?_
    by_cases hwb : w ∈ TopManifold.boundary 3 A
    · exact Or.inl (hUB ⟨hw, hwb⟩)
    · exact Or.inr hwb
  by_contra hy
  obtain ⟨z, hz, hzi, hzB⟩ := (S.isConnected_fibre x).isPreconnected _ _ isOpen_interior
    (hB.preimage continuous_subtype_val).isOpen_compl (fun z _ =>
      (em ((z : Y) ∈ B)).imp (hev z) id) ⟨x, S.fibres.refl x, hev x hx⟩
    ⟨y, S.fibres.symm hxy, hy⟩
  rcases interior_subset hzi with h | h
  · exact hzB h
  · exact h (hsub hz)

/-- The point `s` of the edge of the closed upper half plane. -/
private def edge (s : ℝ) : {z : ℂ // 0 ≤ z.im} :=
  ⟨s, by simp⟩

private theorem continuous_edge : Continuous edge :=
  Complex.continuous_ofReal.subtype_mk _

private theorem eq_edge_of_im_eq_zero {w : {z : ℂ // 0 ≤ z.im}} (h : w.1.im = 0) :
    w = edge w.1.re :=
  Subtype.ext (Complex.ext (by simp [edge]) (by simp [edge, h]))

/-- The closed upper half plane shrunk into the disc of radius `ε`. -/
private def shrink {ε : ℝ} (hε : 0 < ε) (z : {z : ℂ // 0 ≤ z.im}) : {z : ℂ // 0 ≤ z.im} :=
  ⟨OpenPartialHomeomorph.univBall (0 : ℂ) ε z, (univBall_im_nonneg_iff hε z).1.2 z.2⟩

private theorem isOpenEmbedding_shrink {ε : ℝ} (hε : 0 < ε) : IsOpenEmbedding (shrink hε) :=
  (((OpenPartialHomeomorph.univBall (0 : ℂ) ε).isOpenEmbedding
    (OpenPartialHomeomorph.univBall_source _ _)).restrictPreimage {z : ℂ | 0 ≤ z.im}).comp
      (Homeomorph.setCongr (s := {z : ℂ | 0 ≤ z.im})
        (Set.ext fun z => ((univBall_im_nonneg_iff hε z).1).symm)).isOpenEmbedding

/-- A half tube at a point of the common part, shrunk until its edge lies in a half tube of the
other part. -/
private theorem exists_halfTube_edge_mem (SA : SeifertFibration A) (SB : SeifertFibration B)
    (hB : IsClosed B)
    (hagree : ∀ (x y : A) (x' y' : B), (x : Y) = x' → (y : Y) = y' →
      (SA.fibres x y ↔ SB.fibres x' y'))
    (hbdA : ∀ x : A, (x : Y) ∈ B →
      x ∈ TopManifold.boundary 3 A ∧ Subtype.val ⁻¹' B ∈ 𝓝[TopManifold.boundary 3 A] x)
    {β : {z : ℂ // 0 ≤ z.im} × Circle → B} (hβ : IsOpenEmbedding β)
    (hβs : ∀ a y, SB.fibres (β a) y → y ∈ range β) {x : A} (hxB : (x : Y) ∈ B)
    (hxβ : ∃ b, (β b : Y) = x) :
    ∃ α : {z : ℂ // 0 ≤ z.im} × Circle → A, IsOpenEmbedding α ∧
      (∃ θ, α (⟨0, le_rfl⟩, θ) = x) ∧ (∀ a b, SA.fibres (α a) (α b) ↔ a.1 = b.1) ∧
        (∀ a y, SA.fibres (α a) y → y ∈ range α) ∧
          (∀ a, α a ∈ TopManifold.boundary 3 A ↔ a.1.1.im = 0) ∧
            ∀ c : ℝ × Circle, ∃ b, (β b : Y) = α (edge c.1, c.2) := by
  obtain ⟨α₀, hα₀, ⟨θ₀, hθ₀⟩, hα₀r, hα₀s, hα₀b⟩ := exists_halfTube SA (hbdA x hxB).1
  -- near the point the edge of the half tube lies in the other one
  obtain ⟨O, hO, hOβ⟩ := isOpen_induced_iff.1 hβ.isOpen_range
  obtain ⟨b₁, hb₁⟩ := hxβ
  let γ : ℝ → A := fun s => α₀ (edge s, θ₀)
  have hγc : Continuous γ := hα₀.continuous.comp (continuous_edge.prodMk continuous_const)
  have hγ0 : γ 0 = x :=
    (congrArg α₀ (Prod.ext (Subtype.ext (by simp [edge])) rfl)).trans hθ₀
  have hγb : ∀ s, γ s ∈ TopManifold.boundary 3 A := fun s => (hα₀b _).2 (by simp [edge])
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), (γ s : Y) ∈ B ∧ (γ s : Y) ∈ O := by
    refine Filter.Eventually.and ?_ ?_
    · have h := (tendsto_nhdsWithin_iff.2 ⟨hγc.tendsto 0, Eventually.of_forall hγb⟩)
      rw [hγ0] at h
      exact h (hbdA x hxB).2
    · refine (continuous_subtype_val.comp hγc).continuousAt.preimage_mem_nhds (hO.mem_nhds ?_)
      simp only [Function.comp_apply, hγ0, ← hb₁]
      exact hOβ.ge ⟨b₁, rfl⟩
  obtain ⟨ε, hε, hevε⟩ := Metric.eventually_nhds_iff.1 hev
  have hφ := isOpenEmbedding_shrink hε
  let α : {z : ℂ // 0 ≤ z.im} × Circle → A := fun b => α₀ (shrink hε b.1, b.2)
  refine ⟨α, hα₀.comp (hφ.prodMap IsOpenEmbedding.id), ⟨θ₀, ?_⟩,
    fun a b => (hα₀r _ _).trans hφ.injective.eq_iff, fun a y h => ?_,
    fun a => (hα₀b _).trans (univBall_im_nonneg_iff hε a.1.1).2, fun c => ?_⟩
  · have h0 : shrink hε ⟨0, le_rfl⟩ = ⟨0, le_rfl⟩ := Subtype.ext (by simp [shrink])
    simp only [α, h0, hθ₀]
  · obtain ⟨⟨z, θ⟩, rfl⟩ := hα₀s _ y h
    exact ⟨(a.1, θ), congrArg α₀ (Prod.ext ((hα₀r (shrink hε a.1, a.2) (z, θ)).1 h) rfl)⟩
  · obtain ⟨s, θ⟩ := c
    set u := (shrink hε (edge s)).1.re
    have hu : shrink hε (edge s) = edge u :=
      eq_edge_of_im_eq_zero ((univBall_im_nonneg_iff hε _).2.2 (by simp [edge]))
    obtain ⟨h1, h2⟩ := hevε (show dist u 0 < ε by
      rw [Real.dist_eq, sub_zero]
      refine (Complex.abs_re_le_norm _).trans_lt (mem_ball_zero_iff.1 ?_)
      rw [← OpenPartialHomeomorph.univBall_target (0 : ℂ) hε]
      exact (OpenPartialHomeomorph.univBall (0 : ℂ) ε).map_source
        (by simp [OpenPartialHomeomorph.univBall_source]))
    have hrel : SA.fibres (γ u) (α₀ (shrink hε (edge s), θ)) := (hα₀r _ _).2 hu.symm
    obtain ⟨b, hb⟩ := hOβ.le (show (⟨γ u, h1⟩ : B) ∈ Subtype.val ⁻¹' O from h2)
    obtain ⟨b', hb'⟩ := hβs b ⟨_, mem_of_rel_of_nhdsWithin_boundary SA hB hbdA h1 hrel⟩
      (hb ▸ (hagree _ _ ⟨γ u, h1⟩ _ rfl rfl).1 hrel)
    exact ⟨b', congrArg Subtype.val hb'⟩

/-- A half tube of the second part, in coordinates in which it has the same edge as a half tube
of the first. -/
private theorem exists_halfTube_edge_eq (SA : SeifertFibration A) (SB : SeifertFibration B)
    (hA : IsClosed A)
    (hagree : ∀ (x y : A) (x' y' : B), (x : Y) = x' → (y : Y) = y' →
      (SA.fibres x y ↔ SB.fibres x' y'))
    (hbdB : ∀ x : B, (x : Y) ∈ A →
      x ∈ TopManifold.boundary 3 B ∧ Subtype.val ⁻¹' A ∈ 𝓝[TopManifold.boundary 3 B] x)
    {α : {z : ℂ // 0 ≤ z.im} × Circle → A} (hα : IsOpenEmbedding α)
    (hαr : ∀ a b, SA.fibres (α a) (α b) ↔ a.1 = b.1)
    (hαs : ∀ a y, SA.fibres (α a) y → y ∈ range α)
    {β : {z : ℂ // 0 ≤ z.im} × Circle → B} (hβ : IsOpenEmbedding β)
    (hβr : ∀ a b, SB.fibres (β a) (β b) ↔ a.1 = b.1)
    (hβs : ∀ a y, SB.fibres (β a) y → y ∈ range β)
    (hβb : ∀ a, β a ∈ TopManifold.boundary 3 B ↔ a.1.1.im = 0)
    (hedge : ∀ c : ℝ × Circle, ∃ b, (β b : Y) = α (edge c.1, c.2)) :
    ∃ β' : {z : ℂ // 0 ≤ z.im} × Circle → B, IsOpenEmbedding β' ∧
      (∀ a b, SB.fibres (β' a) (β' b) ↔ a.1 = b.1) ∧
        (∀ a y, SB.fibres (β' a) y → y ∈ range β') ∧
          (∀ a, β' a ∈ TopManifold.boundary 3 B ↔ a.1.1.im = 0) ∧
            ∀ a, a.1.1.im = 0 → (β' a : Y) = α a := by
  choose k hk using hedge
  have hk0 : ∀ c, (k c).1.1.im = 0 := fun c =>
    (hβb _).1 (hbdB (β (k c)) (hk c ▸ (α _).2)).1
  have hkfst : ∀ s θ θ', (k (s, θ)).1 = (k (s, θ')).1 := fun s θ θ' =>
    (hβr _ _).1 ((hagree _ _ _ _ (hk (s, θ)).symm (hk (s, θ')).symm).1 ((hαr _ _).2 rfl))
  have hkc : Continuous k := hβ.isEmbedding.continuous_iff.2 (continuous_induced_rng.2 <| by
    have h : Continuous fun c : ℝ × Circle => (α (edge c.1, c.2) : Y) :=
      continuous_subtype_val.comp
        (hα.continuous.comp ((continuous_edge.comp continuous_fst).prodMk continuous_snd))
    exact h.congr fun c => (hk c).symm)
  let g : ℝ → ℝ := fun s => (k (s, 1)).1.1.re
  let T : ℝ × Circle → ℝ × Circle := fun c => ((k c).1.1.re, (k c).2)
  have hTc : Continuous T := by fun_prop
  have hTg : ∀ c, (T c).1 = g c.1 := fun c =>
    congrArg (fun w : {z : ℂ // 0 ≤ z.im} => w.1.re) (hkfst c.1 c.2 1)
  have hkT : ∀ c, k c = (edge (T c).1, (T c).2) := fun c =>
    Prod.ext (eq_edge_of_im_eq_zero (hk0 c)) rfl
  have hgc : Continuous g := by fun_prop
  have hginj : Function.Injective g := fun s s' h => by
    have h1 : (k (s, 1)).1 = (k (s', 1)).1 := by
      rw [hkT, hkT (s', 1)]
      exact congrArg edge h
    have h2 := (hαr (edge s, 1) (edge s', 1)).1
      ((hagree _ _ _ _ (hk (s, 1)).symm (hk (s', 1)).symm).2 ((hβr _ _).2 h1))
    simpa [edge] using congrArg (fun w : {z : ℂ // 0 ≤ z.im} => w.1.re) h2
  have hTinj : ∀ s, Function.Injective fun θ => T (s, θ) := fun s θ θ' h => by
    have h1 : k (s, θ) = k (s, θ') := by
      rw [hkT, hkT (s, θ')]
      exact congrArg (fun c : ℝ × Circle => (edge c.1, c.2)) h
    exact (congrArg Prod.snd (hα.injective (Subtype.ext (((hk _).symm.trans
      (congrArg (fun b => (β b : Y)) h1)).trans (hk (s, θ'))))) :)
  have hTsurj : ∀ (s : ℝ) (c : ℝ × Circle), c.1 = g s → ∃ θ, T (s, θ) = c := by
    rintro s ⟨u, η⟩ (rfl : u = g s)
    have hrel : SB.fibres (β (k (s, 1))) (β (edge (g s), η)) :=
      (hβr _ _).2 (congrArg Prod.fst (hkT (s, 1)) :)
    have hA' : (β (edge (g s), η) : Y) ∈ A :=
      mem_of_rel_of_nhdsWithin_boundary SB hA hbdB (hk (s, 1) ▸ (α _).2) hrel
    have hrel' := (hagree _ ⟨_, hA'⟩ _ _ (hk (s, 1)).symm rfl).2 hrel
    obtain ⟨⟨w, θ⟩, hθ⟩ := hαs (edge s, 1) _ hrel'
    have hw : edge s = w := (hαr (edge s, 1) (w, θ)).1 (hθ ▸ hrel')
    refine ⟨θ, ?_⟩
    have h1 : β (k (s, θ)) = β (edge (g s), η) :=
      Subtype.ext ((hk (s, θ)).trans (by rw [hw]; exact congrArg Subtype.val hθ))
    simp [T, hβ.injective h1, edge]
  obtain ⟨hT, -⟩ := isOpenEmbedding_of_comp_eq (F := Circle) (B := ℝ) continuous_fst
    (isOpenEmbedding_of_injective_real hgc hginj) hTc hTg hTinj fun s c h => hTsurj s c h
  -- the coordinates of the edge, extended constantly in the normal direction
  let K : {z : ℂ // 0 ≤ z.im} × Circle → {z : ℂ // 0 ≤ z.im} × Circle :=
    fun b => halfSplit.symm (Prod.map T id (halfSplit b))
  have hKim : ∀ b, (K b).1.1.im = b.1.1.im := fun _ => rfl
  have hKre : ∀ b, (K b).1.1.re = g b.1.1.re := fun b => hTg (b.1.1.re, b.2)
  refine ⟨fun b => β (K b), hβ.comp (halfSplit.symm.isOpenEmbedding.comp
    ((hT.prodMap IsOpenEmbedding.id).comp halfSplit.isOpenEmbedding)), fun a b => ?_,
    fun a y h => ?_, fun a => hβb (K a), fun b hb => ?_⟩
  · exact (hβr _ _).trans ⟨fun h => Subtype.ext (Complex.ext
      (hginj (by rw [← hKre, ← hKre, h])) (by rw [← hKim a, ← hKim b, h])),
      fun h => Subtype.ext (Complex.ext (by rw [hKre, hKre, h]) (by rw [hKim, hKim, h]))⟩
  · obtain ⟨b, rfl⟩ := hβs _ y h
    have hb : b.1 = (K a).1 := ((hβr _ _).1 h).symm
    obtain ⟨θ, hθ⟩ := hTsurj a.1.1.re (b.1.1.re, b.2) (by rw [hb, hKre])
    refine ⟨(a.1, θ), congrArg β (Prod.ext (Subtype.ext (Complex.ext ?_ ?_)) ?_)⟩
    · exact (congrArg Prod.fst hθ :)
    · rw [hKim, hb, hKim]
    · exact (congrArg Prod.snd hθ :)
  · have h1 : K b = k (b.1.1.re, b.2) :=
      Prod.ext (Subtype.ext (Complex.ext rfl (by rw [hKim, hb, hk0]))) rfl
    simp only [h1, hk, ← eq_edge_of_im_eq_zero hb]

/-- A map that follows an open map into a part sends neighbourhoods to neighbourhoods within
that part. -/
private theorem image_mem_nhdsWithin_of_comp {P Q : Type*} [TopologicalSpace P]
    [TopologicalSpace Q] {s : Set Y} {f : P → s} (hf : IsOpenMap f) {j : P → Q}
    (hj : Continuous j) {Ψ : Q → Y} (h : ∀ b, Ψ (j b) = f b) (b : P) {V : Set Q}
    (hV : V ∈ 𝓝 (j b)) : Ψ '' V ∈ 𝓝[s] Ψ (j b) := by
  rw [h, ← map_nhds_subtype_val]
  refine mem_of_superset
    (image_mem_map (hf.image_mem_nhds (hj.continuousAt.preimage_mem_nhds hV))) ?_
  rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
  exact ⟨j c, hc, h c⟩

/-- Two half tubes in closed parts which cover, with the same edge and meeting the other part
only there, fold into one open tube. -/
private theorem exists_isOpenEmbedding_glue (hA : IsClosed A) (hB : IsClosed B)
    (hAB : A ∪ B = univ) {α : {z : ℂ // 0 ≤ z.im} × Circle → A} (hα : IsOpenEmbedding α)
    {β : {z : ℂ // 0 ≤ z.im} × Circle → B} (hβ : IsOpenEmbedding β)
    (hαB : ∀ a, (α a : Y) ∈ B → a.1.1.im = 0) (hβA : ∀ a, (β a : Y) ∈ A → a.1.1.im = 0)
    (hαβ : ∀ a, a.1.1.im = 0 → (β a : Y) = α a) :
    ∃ Ψ : ℂ × Circle → Y, IsOpenEmbedding Ψ ∧ (∀ a, Ψ a ∈ A ↔ 0 ≤ a.1.im) ∧
      (∀ a, Ψ a ∈ B ↔ a.1.im ≤ 0) ∧ (∀ a, 0 ≤ a.1.im → Ψ a = α (fold a.1, a.2)) ∧
        ∀ a, a.1.im ≤ 0 → Ψ a = β (fold a.1, a.2) := by
  let Ψ : ℂ × Circle → Y := fun a =>
    if 0 ≤ a.1.im then (α (fold a.1, a.2) : Y) else β (fold a.1, a.2)
  have hup : ∀ a : ℂ × Circle, 0 ≤ a.1.im → Ψ a = α (fold a.1, a.2) := fun a ha => if_pos ha
  have hdown : ∀ a : ℂ × Circle, a.1.im ≤ 0 → Ψ a = β (fold a.1, a.2) := fun a ha => by
    rcases ha.lt_or_eq with h | h
    · exact if_neg h.not_ge
    · rw [hup a h.ge]
      exact (hαβ _ (by simp [fold, h])).symm
  have hmemA : ∀ a, Ψ a ∈ A ↔ 0 ≤ a.1.im := fun a => by
    refine ⟨fun h => le_of_not_gt fun hneg => ?_, fun h => hup a h ▸ (α _).2⟩
    rw [hdown a hneg.le] at h
    exact hneg.ne (abs_eq_zero.1 (hβA _ h))
  have hmemB : ∀ a, Ψ a ∈ B ↔ a.1.im ≤ 0 := fun a => by
    refine ⟨fun h => le_of_not_gt fun hpos => ?_, fun h => hdown a h ▸ (β _).2⟩
    rw [hup a hpos.le] at h
    exact hpos.ne' (abs_eq_zero.1 (hαB _ h))
  have hinj : Function.Injective Ψ := fun a b h => by
    rcases le_total 0 a.1.im with ha | ha
    · have hb := (hmemA b).1 (h ▸ (hmemA a).2 ha)
      rw [hup a ha, hup b hb] at h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hα.injective (Subtype.ext h))
      refine Prod.ext (Complex.ext (congrArg (fun w => w.1.re) h1 :) ?_) h2
      simpa [fold, abs_of_nonneg, ha, hb] using congrArg (fun w => w.1.im) h1
    · have hb := (hmemB b).1 (h ▸ (hmemB a).2 ha)
      rw [hdown a ha, hdown b hb] at h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hβ.injective (Subtype.ext h))
      refine Prod.ext (Complex.ext (congrArg (fun w => w.1.re) h1 :) ?_) h2
      simpa [fold, abs_of_nonpos, ha, hb] using congrArg (fun w => w.1.im) h1
  have hc : Continuous Ψ := by
    refine Continuous.if_le ?_ ?_ continuous_const (Complex.continuous_im.comp continuous_fst)
      fun a h => (hup a h.le).symm.trans (hdown a h.ge)
    · exact continuous_subtype_val.comp (hα.continuous.comp
        ((continuous_fold.comp continuous_fst).prodMk continuous_snd))
    · exact continuous_subtype_val.comp (hβ.continuous.comp
        ((continuous_fold.comp continuous_fst).prodMk continuous_snd))
  refine ⟨Ψ, .of_continuous_injective_isOpenMap hc hinj (IsOpenMap.of_nhds_le fun a W hW => ?_),
    hmemA, hmemB, hup, hdown⟩
  have hV : Ψ ⁻¹' W ∈ 𝓝 a := hW
  refine mem_of_superset ?_ (image_preimage_subset Ψ W)
  rw [← nhdsWithin_univ, ← hAB, nhdsWithin_union, mem_sup]
  constructor
  · by_cases ha : 0 ≤ a.1.im
    · have e : ((fold a.1 : ℂ), a.2) = a := Prod.ext (Complex.ext rfl (abs_of_nonneg ha)) rfl
      rw [← e] at hV ⊢
      exact image_mem_nhdsWithin_of_comp hα.isOpenMap
        (j := fun b : {z : ℂ // 0 ≤ z.im} × Circle => ((b.1 : ℂ), b.2)) (by fun_prop)
        (fun b => by rw [hup _ b.1.2, fold_coe]) (fold a.1, a.2) hV
    · exact mem_of_superset (inter_mem_nhdsWithin A
        (hA.isOpen_compl.mem_nhds fun h => ha ((hmemA a).1 h))) fun y hy => absurd hy.1 hy.2
  · by_cases ha : a.1.im ≤ 0
    · have e : ((starRingEnd ℂ) (fold a.1 : ℂ), a.2) = a :=
        Prod.ext (Complex.ext rfl (by simp [fold, abs_of_nonpos ha])) rfl
      rw [← e] at hV ⊢
      refine image_mem_nhdsWithin_of_comp hβ.isOpenMap
        (j := fun b : {z : ℂ // 0 ≤ z.im} × Circle => ((starRingEnd ℂ) (b.1 : ℂ), b.2))
        (by fun_prop) (fun b => ?_) (fold a.1, a.2) hV
      have h : fold ((starRingEnd ℂ) (b.1 : ℂ)) = b.1 :=
        Subtype.ext (Complex.ext rfl (by simp [fold, abs_of_nonneg b.1.2]))
      rw [hdown _ (by simp [b.1.2]), h]
    · exact mem_of_superset (inter_mem_nhdsWithin B
        (hB.isOpen_compl.mem_nhds fun h => ha ((hmemB a).1 h))) fun y hy => absurd hy.1 hy.2

/-- Across a common fibre the two parts form one tube of type `(0, 1)`. -/
theorem exists_gluedTube (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∪ B = univ)
    (SA : SeifertFibration A) (SB : SeifertFibration B)
    (hagree : ∀ (x y : A) (x' y' : B), (x : Y) = x' → (y : Y) = y' →
      (SA.fibres x y ↔ SB.fibres x' y'))
    (hbdA : ∀ x : A, (x : Y) ∈ B →
      x ∈ TopManifold.boundary 3 A ∧ Subtype.val ⁻¹' B ∈ 𝓝[TopManifold.boundary 3 A] x)
    (hbdB : ∀ x : B, (x : Y) ∈ A →
      x ∈ TopManifold.boundary 3 B ∧ Subtype.val ⁻¹' A ∈ 𝓝[TopManifold.boundary 3 B] x)
    {r : Setoid Y}
    (hr : ∀ x y, r x y ↔ (∃ a b : A, SA.fibres a b ∧ (a : Y) = x ∧ (b : Y) = y) ∨
      ∃ a b : B, SB.fibres a b ∧ (a : Y) = x ∧ (b : Y) = y)
    {x : Y} (hxA : x ∈ A) (hxB : x ∈ B) :
    ∃ Ψ : ℂ × Circle → Y, IsOpenEmbedding Ψ ∧ (∃ θ, Ψ (0, θ) = x) ∧
      (∀ a b, r (Ψ a) (Ψ b) ↔ a.1 = b.1) ∧ ∀ a y, r (Ψ a) y → y ∈ range Ψ := by
  obtain ⟨β₀, hβ₀, ⟨θ₁, hθ₁⟩, hβ₀r, hβ₀s, hβ₀b⟩ := exists_halfTube SB (hbdB ⟨x, hxB⟩ hxA).1
  obtain ⟨α, hα, ⟨θ₀, hθ₀⟩, hαr, hαs, hαb, hedge⟩ := exists_halfTube_edge_mem SA SB hB hagree
    hbdA hβ₀ hβ₀s (x := ⟨x, hxA⟩) hxB ⟨_, congrArg Subtype.val hθ₁⟩
  obtain ⟨β, hβ, hβr, hβs, hβb, hαβ⟩ := exists_halfTube_edge_eq SA SB hA hagree hbdB hα hαr hαs
    hβ₀ hβ₀r hβ₀s hβ₀b hedge
  obtain ⟨Ψ, hΨ, hmemA, hmemB, hup, hdown⟩ := exists_isOpenEmbedding_glue hA hB hAB hα hβ
    (fun a h => (hαb a).1 (hbdA _ h).1) (fun a h => (hβb a).1 (hbdB _ h).1) hαβ
  have hrA : ∀ a b : ℂ × Circle, 0 ≤ a.1.im → 0 ≤ b.1.im →
      ∀ (ha : Ψ a ∈ A) (hb : Ψ b ∈ A), SA.fibres ⟨_, ha⟩ ⟨_, hb⟩ ↔ a.1 = b.1 := by
    intro a b ha hb _ _
    simp only [hup a ha, hup b hb, Subtype.coe_eta, hαr]
    exact ⟨fun h => Complex.ext (congrArg (fun w : {z : ℂ // 0 ≤ z.im} => w.1.re) h :)
      (by simpa [fold, abs_of_nonneg, ha, hb] using
        congrArg (fun w : {z : ℂ // 0 ≤ z.im} => w.1.im) h), fun h => by rw [h]⟩
  have hrB : ∀ a b : ℂ × Circle, a.1.im ≤ 0 → b.1.im ≤ 0 →
      ∀ (ha : Ψ a ∈ B) (hb : Ψ b ∈ B), SB.fibres ⟨_, ha⟩ ⟨_, hb⟩ ↔ a.1 = b.1 := by
    intro a b ha hb _ _
    simp only [hdown a ha, hdown b hb, Subtype.coe_eta, hβr]
    exact ⟨fun h => Complex.ext (congrArg (fun w : {z : ℂ // 0 ≤ z.im} => w.1.re) h :)
      (by simpa [fold, abs_of_nonpos, ha, hb] using
        congrArg (fun w : {z : ℂ // 0 ≤ z.im} => w.1.im) h), fun h => by rw [h]⟩
  refine ⟨Ψ, hΨ, ⟨θ₀, ?_⟩, fun a b => ⟨?_, ?_⟩, fun a y hy => ?_⟩
  · rw [hup _ le_rfl, show fold 0 = ⟨0, le_rfl⟩ from fold_coe ⟨0, le_rfl⟩, hθ₀]
  · rw [hr]
    rintro (⟨⟨u, hu'⟩, ⟨v, hv'⟩, h, hu, hv⟩ | ⟨⟨u, hu'⟩, ⟨v, hv'⟩, h, hu, hv⟩)
    · subst hu hv
      exact (hrA a b ((hmemA a).1 hu') ((hmemA b).1 hv') hu' hv').1 h
    · subst hu hv
      exact (hrB a b ((hmemB a).1 hu') ((hmemB b).1 hv') hu' hv').1 h
  · intro h
    rw [hr]
    rcases le_total 0 a.1.im with ha | ha
    · exact Or.inl ⟨⟨_, (hmemA a).2 ha⟩, ⟨_, (hmemA b).2 (h ▸ ha)⟩,
        (hrA a b ha (h ▸ ha) _ _).2 h, rfl, rfl⟩
    · exact Or.inr ⟨⟨_, (hmemB a).2 ha⟩, ⟨_, (hmemB b).2 (h ▸ ha)⟩,
        (hrB a b ha (h ▸ ha) _ _).2 h, rfl, rfl⟩
  · rcases (hr _ _).1 hy with ⟨u, v, h, hu, rfl⟩ | ⟨u, v, h, hu, rfl⟩
    · have ha := (hmemA a).1 (hu ▸ u.2)
      obtain rfl : u = α (fold a.1, a.2) := Subtype.ext (hu.trans (hup a ha))
      obtain ⟨b, rfl⟩ := hαs _ v h
      exact ⟨((b.1 : ℂ), b.2), by rw [hup _ b.1.2, fold_coe]⟩
    · have ha := (hmemB a).1 (hu ▸ u.2)
      obtain rfl : u = β (fold a.1, a.2) := Subtype.ext (hu.trans (hdown a ha))
      obtain ⟨b, rfl⟩ := hβs _ v h
      refine ⟨((starRingEnd ℂ) (b.1 : ℂ), b.2), ?_⟩
      have h : fold ((starRingEnd ℂ) (b.1 : ℂ)) = b.1 :=
        Subtype.ext (Complex.ext rfl (by simp [fold, abs_of_nonneg b.1.2]))
      rw [hdown _ (by simp [b.1.2]), h]

end NormalSurfaces.TorusFamily
