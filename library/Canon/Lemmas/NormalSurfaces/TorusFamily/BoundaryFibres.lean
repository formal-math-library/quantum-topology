/-
The fibres on a boundary torus of a Seifert fibred space.
-/
import Canon.Lemmas.CircleFibration.SolidKleinBottle
import Canon.Lemmas.Manifold3.SeifertBoundary
import Canon.Lemmas.Manifold3.SeifertVolume.BoundaryCircles

/-!
# Fibres on a boundary torus

The fibres of a Seifert fibration on a boundary component of a compact space which is a torus are
the circles `{u} × S¹` in suitable coordinates of the torus.

Route: the component is the boundary over a circle of fibres, hence a circle bundle over a circle,
so the mapping torus of the identity or of the inversion of the circle; the second is not a torus.

## Main results

* `NormalSurfaces.TorusFamily.mem_connectedComponentIn_boundary_of_rel`: boundary components are
  unions of fibres.
* `NormalSurfaces.TorusFamily.exists_homeomorph_fibres`: the coordinates.
-/

noncomputable section

open Set Topology Manifold3
open scoped Real

namespace NormalSurfaces.TorusFamily

variable {X : Type} [TopologicalSpace X]

/-- A fibre that meets a boundary component lies in it. -/
theorem mem_connectedComponentIn_boundary_of_rel (S : SeifertFibration X) {x y z : X}
    (hy : y ∈ connectedComponentIn (TopManifold.boundary 3 X) x) (hzy : S.fibres.r z y) :
    z ∈ connectedComponentIn (TopManifold.boundary 3 X) x := by
  rw [connectedComponentIn_eq hy]
  exact (S.isConnected_fibre y).isPreconnected.subset_connectedComponentIn (S.fibres.refl y)
    (fun w hw => S.mem_boundary_of_rel (connectedComponentIn_subset _ _ hy) hw) hzy

/-- The boundary component of a point lies over a circle of fibres. -/
private theorem exists_circle_of_mem_boundary [CompactSpace X] (S : SeifertFibration X)
    {B : Set (Quotient S.fibres)} (hB : S.fibreMk ⁻¹' B = TopManifold.boundary 3 X) {x : X}
    (hx : x ∈ TopManifold.boundary 3 X) :
    ∃ γ : Circle → ↥B, IsEmbedding γ ∧ ∀ y : ↥(S.fibreMk ⁻¹' B),
      (y : X) ∈ connectedComponentIn (TopManifold.boundary 3 X) x ↔
        B.restrictPreimage S.fibreMk y ∈ range γ := by
  have : T2Space X := S.isOrientableManifold.t2Space
  have := S.t2Space_fibreSpace
  obtain ⟨-, -, hchart, -, -⟩ := S.isOrientableManifold
  have hBeq : B = S.fibreMk '' TopManifold.boundary 3 X :=
    hB ▸ (image_preimage_eq B S.fibreMk_surjective).symm
  have : CompactSpace ↥B := isCompact_iff_compactSpace.1 (hBeq ▸
    (TopManifold.isClosed_boundary_of_forall_exists_chart fun y =>
      ⟨chartAt (EuclideanHalfSpace 3) y, mem_chart_source _ y⟩).isCompact.image
        S.continuous_fibreMk)
  set π' : ↥(S.fibreMk ⁻¹' B) → ↥B := B.restrictPreimage S.fibreMk
  have hπs : Function.Surjective π' := fun b => by
    obtain ⟨y, hy⟩ := S.fibreMk_surjective b.1
    exact ⟨⟨y, by rw [mem_preimage, hy]; exact b.2⟩, Subtype.ext hy⟩
  have hπq : IsQuotientMap π' := (S.isOpenMap_fibreMk.restrictPreimage B).isQuotientMap
    S.continuous_fibreMk.restrictPreimage hπs
  choose g Θ hg hgb hΘ hpΘ hΘr using S.exists_boundary_arc hB
  set x' : ↥(S.fibreMk ⁻¹' B) := ⟨x, hB.symm ▸ hx⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun b => range (g b))
    (fun b => (hg b).isOpen_range) fun b _ => mem_iUnion.2 ⟨b, hgb b⟩
  obtain ⟨𝒞, -, h𝒞dis, h𝒞un, h𝒞⟩ := OpenArc.exists_finite_pairwiseDisjoint_of_finite
    (t.finite_toSet.image g) (by rintro _ ⟨b, -, rfl⟩; exact hg b)
  have hcov : ∀ b, ∃ C ∈ 𝒞, b ∈ C := fun b => by
    obtain ⟨b', hb', hbb'⟩ := mem_iUnion₂.1 (ht (mem_univ b))
    exact mem_sUnion.1 (h𝒞un.symm ▸ mem_iUnion₂.2 ⟨g b', mem_image_of_mem g hb', hbb'⟩)
  obtain ⟨C, hC, hxC⟩ := hcov (π' x')
  have hCclosed : IsClosed C := by
    have hCeq : Cᶜ = ⋃₀ (𝒞 \ {C}) := by
      ext y
      refine ⟨fun hy => ?_, fun ⟨C', hC', hy⟩ hy' =>
        disjoint_left.1 (h𝒞dis hC'.1 hC hC'.2) hy hy'⟩
      obtain ⟨C', hC', hy'⟩ := hcov y
      exact ⟨C', ⟨hC', fun h => hy (h ▸ hy')⟩, hy'⟩
    exact ⟨hCeq ▸ isOpen_sUnion fun C' hC' => (h𝒞 C' hC'.1).1⟩
  obtain ⟨γ, hγ, hγr⟩ : ∃ γ : Circle → ↥B, IsEmbedding γ ∧ range γ = C :=
    (h𝒞 C hC).2.resolve_left fun ⟨χ, hχ, hχr⟩ => noncompact_univ ℝ
      (hχ.isEmbedding.isCompact_iff.2 (by rw [image_univ, hχr]; exact hCclosed.isCompact))
  have hcomp : C = connectedComponent (π' x') :=
    Subset.antisymm ((hγr ▸ isPreconnected_range hγ.continuous).subset_connectedComponent hxC)
      (IsClopen.connectedComponent_subset ⟨hCclosed, (h𝒞 C hC).1⟩ hxC)
  refine ⟨γ, hγ, fun y => ?_⟩
  have hfibres : ∀ b, IsConnected (π' ⁻¹' {b}) := fun b => by
    obtain ⟨y, rfl⟩ := hπs b
    refine ⟨⟨y, rfl⟩, IsInducing.subtypeVal.isPreconnected_image.1 ?_⟩
    convert (S.isConnected_fibre (y : X)).isPreconnected using 1
    ext z
    refine ⟨?_, fun hz => ⟨⟨z, ?_⟩, Subtype.ext (S.fibreMk_eq_iff.2 hz), rfl⟩⟩
    · rintro ⟨w, hw, rfl⟩
      exact S.fibreMk_eq_iff.1 (congrArg Subtype.val hw)
    · change S.fibreMk z ∈ B
      rw [S.fibreMk_eq_iff.2 hz]
      exact y.2
  rw [hγr, hcomp, show connectedComponentIn (TopManifold.boundary 3 X) x =
      Subtype.val '' connectedComponent x' by rw [← connectedComponentIn_eq_image, hB],
    Subtype.val_injective.mem_set_image,
    ← hπq.isCoinducing.preimage_connectedComponent hfibres x', mem_preimage]

/-- Along a map of the plane into the fibres of the boundary, the boundary is locally a product
with the circle. -/
private theorem exists_isTrivialPullback_boundary (S : SeifertFibration X)
    {B : Set (Quotient S.fibres)} (hB : S.fibreMk ⁻¹' B = TopManifold.boundary 3 X)
    {f : ℝ × ℝ → ↥B} (hfc : Continuous f) (b : ℝ × ℝ) :
    ∃ A ∈ 𝓝 b, ∃ (Φ : ↥(S.fibreMk ⁻¹' B) × (ℝ × ℝ) → Circle)
      (Ψ : (ℝ × ℝ) × Circle → ↥(S.fibreMk ⁻¹' B)),
        IsTrivialPullback (B.restrictPreimage S.fibreMk) f A Φ Ψ := by
  choose g Θ hg hgb hΘ hpΘ hΘr using S.exists_boundary_arc hB
  set π' : ↥(S.fibreMk ⁻¹' B) → ↥B := B.restrictPreimage S.fibreMk
  let G := (hg (f b)).toOpenPartialHomeomorph (g (f b))
  let Λ := (hΘ (f b)).toOpenPartialHomeomorph (Θ (f b))
  have hmem : ∀ {z : ↥(S.fibreMk ⁻¹' B) × (ℝ × ℝ)},
      z.2 ∈ f ⁻¹' range (g (f b)) → π' z.1 = f z.2 → z.1 ∈ Λ.target := fun {z} hz hπ => by
    simp only [Λ, IsOpenEmbedding.toOpenPartialHomeomorph_target]
    rw [hΘr, mem_preimage]
    rwa [hπ]
  have hG : ∀ b' ∈ f ⁻¹' range (g (f b)), g (f b) (G.symm (f b')) = f b' := fun b' hb' =>
    G.right_inv (by simpa [G] using hb')
  refine ⟨f ⁻¹' range (g (f b)), ((hg (f b)).isOpen_range.preimage hfc).mem_nhds (hgb (f b)),
    fun z => (Λ.symm z.1).2, fun z => Θ (f b) (G.symm (f z.1), z.2), ?_, ?_,
    fun b' hb' v => (hpΘ (f b) _).trans (hG b' hb'), fun b' hb' v => ?_, fun y b' hb' hy => ?_⟩
  · exact continuous_snd.comp_continuousOn
      (Λ.symm.continuousOn.comp continuous_fst.continuousOn fun z hz => hmem hz.1 hz.2)
  · refine (hΘ (f b)).continuous.comp_continuousOn
      ((G.symm.continuousOn.comp (hfc.comp continuous_fst).continuousOn fun z hz => ?_).prodMk
        continuous_snd.continuousOn)
    simpa [G] using hz.1
  · exact congrArg Prod.snd (Λ.left_inv (x := (G.symm (f b'), v)) (by simp [Λ]))
  · have hr : Θ (f b) (Λ.symm y) = y := Λ.right_inv (hmem (z := (y, b')) hb' hy)
    have h1 : G.symm (f b') = (Λ.symm y).1 := (hg (f b)).injective
      ((hG b' hb').trans ((hpΘ (f b) _).symm.trans ((congrArg π' hr).trans hy)).symm)
    exact (congrArg (fun a => Θ (f b) (a, (Λ.symm y).2)) h1).trans hr

/-- A periodic parametrisation of a component over a circle of fibres gives coordinates in which
the fibres are the circles `{u} × S¹`. -/
private theorem exists_homeomorph_of_periodic_param [T2Space X] (S : SeifertFibration X)
    {B : Set (Quotient S.fibres)}
    {γ : Circle → ↥B} (hγ : Function.Injective γ) {P : (ℝ × ℝ) × Circle → ↥(S.fibreMk ⁻¹' B)}
    (hPc : Continuous P)
    (hPp : ∀ q, B.restrictPreimage S.fibreMk (P q) = γ (Circle.exp (2 * π * q.1.1)))
    (hPJ : ∀ s t v, P ((s + 1, t), v) = P ((s, t), v))
    (hPinj : ∀ b, Function.Injective fun v => P (b, v)) {F : Set X}
    (hPF : ∀ q, (P q : X) ∈ F) (hFP : ∀ y : F, ∃ s v, (P ((s, 0), v) : X) = y) :
    ∃ h : Circle × Circle ≃ₜ F, ∀ a b, S.fibres.r (h a) (h b) ↔ a.1 = b.1 := by
  obtain ⟨e, hec, he⟩ := exists_descend_annulus hPc hPJ
  have hP : ∀ a : Circle × Circle, ∃ s, a.1 = Circle.exp (2 * π * s) ∧
      e ((a.1, 0), a.2) = P ((s, 0), a.2) := fun a => by
    obtain ⟨s, hs⟩ := Circle.exp_surjective a.1
    refine ⟨s / (2 * π), by rw [← hs]; congr 1; field_simp, ?_⟩
    rw [← he, show (2 * π * (s / (2 * π))) = s by field_simp, hs]
  have hrel : ∀ a b : Circle × Circle,
      S.fibres.r (e ((a.1, 0), a.2) : X) (e ((b.1, 0), b.2)) ↔ a.1 = b.1 := fun a b => by
    obtain ⟨s, hs, ha⟩ := hP a
    obtain ⟨s', hs', hb⟩ := hP b
    rw [ha, hb, ← S.fibreMk_eq_iff]
    change (B.restrictPreimage S.fibreMk (P ((s, 0), a.2))).1 =
      (B.restrictPreimage S.fibreMk (P ((s', 0), b.2))).1 ↔ _
    rw [← Subtype.ext_iff, hPp, hPp, hs, hs']
    exact hγ.eq_iff
  let h₀ : Circle × Circle → F := fun a =>
    ⟨e ((a.1, 0), a.2), by obtain ⟨s, -, ha⟩ := hP a; exact ha ▸ hPF _⟩
  have hinj : Function.Injective h₀ := fun a b hab => by
    have hab' : e ((a.1, 0), a.2) = e ((b.1, 0), b.2) :=
      Subtype.ext (congrArg Subtype.val hab :)
    have h1 : a.1 = b.1 := (hrel a b).1 (hab' ▸ S.fibres.refl _)
    obtain ⟨s, hs, ha⟩ := hP a
    rw [← h1, hs, he, he] at hab'
    exact Prod.ext h1 (hPinj _ hab')
  have hsurj : Function.Surjective h₀ := fun y => by
    obtain ⟨s, v, hy⟩ := hFP y
    exact ⟨(Circle.exp (2 * π * s), v), Subtype.ext (by simp only [h₀]; rw [he, hy])⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective h₀ ⟨hinj, hsurj⟩)
    ((continuous_subtype_val.comp (hec.comp (by fun_prop))).subtype_mk _), hrel⟩

/-- A component with an inverting parametrisation over a circle of fibres is no torus. -/
private theorem isEmpty_homeomorph_of_inverting_param [T2Space X] (S : SeifertFibration X)
    {B : Set (Quotient S.fibres)}
    {γ : Circle → ↥B} (hγ : Function.Injective γ) {P : (ℝ × ℝ) × Circle → ↥(S.fibreMk ⁻¹' B)}
    (hPc : Continuous P)
    (hPp : ∀ q, B.restrictPreimage S.fibreMk (P q) = γ (Circle.exp (2 * π * q.1.1)))
    (hPJ : ∀ s t v, P ((s + 1, t), v) = P ((s, t), v⁻¹))
    (hPinj : ∀ b, Function.Injective fun v => P (b, v)) {F : Set X}
    (hPF : ∀ q, (P q : X) ∈ F) (hFP : ∀ y : F, ∃ s v, (P ((s, 0), v) : X) = y) :
    IsEmpty (↥F ≃ₜ Circle × Circle) := by
  let Q : Circle × ℝ → F := fun a => ⟨P ((a.2, 0), a.1), hPF _⟩
  have hQc : Continuous Q :=
    (continuous_subtype_val.comp (hPc.comp (by fun_prop))).subtype_mk _
  have hshift : ∀ n a, Q (MappingTorusB.shift (Homeomorph.inv Circle) n a) = Q a :=
    MappingTorusB.apply_shift_of_invariant _ fun a => Subtype.ext (by
      simp only [Q]
      rw [hPJ]
      simp)
  have hfib : ∀ a b, Q a = Q b ↔ MappingTorusB.SameOrbit (Homeomorph.inv Circle) a b := by
    refine fun a b => ⟨fun hab => ?_, fun ⟨n, hn⟩ => hn ▸ (hshift n a).symm⟩
    have hf : γ (Circle.exp (2 * π * a.2)) = γ (Circle.exp (2 * π * b.2)) := by
      rw [← hPp ((a.2, 0), a.1), ← hPp ((b.2, 0), b.1)]
      exact congrArg (B.restrictPreimage S.fibreMk) (Subtype.ext (congrArg Subtype.val hab :))
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hγ hf)
    have hm' : a.2 + ((-m : ℤ) : ℝ) = b.2 := by
      push_cast
      nlinarith [Real.pi_pos]
    have h1 : Q (MappingTorusB.shift (Homeomorph.inv Circle) (-m) a) = Q b :=
      (hshift _ a).trans hab
    refine ⟨-m, (Prod.ext ?_ ?_).symm⟩
    · refine hPinj (b.2, 0) (Subtype.ext ?_)
      have h2 : (P (((MappingTorusB.shift (Homeomorph.inv Circle) (-m) a).2, 0),
          (MappingTorusB.shift (Homeomorph.inv Circle) (-m) a).1) : X) = P ((b.2, 0), b.1) :=
        (congrArg Subtype.val h1 :)
      rwa [MappingTorusB.shift_apply_snd, hm'] at h2
    · rw [MappingTorusB.shift_apply_snd, hm']
  have hQs : Function.Surjective Q := fun y => by
    obtain ⟨s, v, hy⟩ := hFP y
    exact ⟨(v, s), Subtype.ext hy⟩
  have hq : IsQuotientMap Q := by
    let j : Circle × ↥(Icc (0 : ℝ) 1) → Circle × ℝ := Prod.map id Subtype.val
    have hj : Continuous j := continuous_id.prodMap continuous_subtype_val
    have hjs : Function.Surjective (Q ∘ j) := fun y => by
      obtain ⟨a, rfl⟩ := hQs y
      obtain ⟨n, hn, -⟩ := MappingTorusB.existsUnique_shift_mem_Ico (Homeomorph.inv Circle) 0 a
      exact ⟨((MappingTorusB.shift _ n a).1, ⟨_, hn.1, by linarith [hn.2]⟩), hshift n a⟩
    exact .of_comp hj hQc ((hQc.comp hj).isClosedMap.isQuotientMap (hQc.comp hj) hjs)
  exact ⟨fun τ =>
    (MappingTorusB.IsPresentation.isEmpty_homeomorph_torus_of_inv_circle (q := Q) ⟨hq, hfib⟩).elim
      τ.symm⟩

/-- In suitable coordinates of a boundary torus of a compact Seifert fibred space the fibres are
the circles `{u} × S¹`. -/
theorem exists_homeomorph_fibres [CompactSpace X] (S : SeifertFibration X) {x : X}
    (hx : x ∈ TopManifold.boundary 3 X)
    (hT : Nonempty (connectedComponentIn (TopManifold.boundary 3 X) x ≃ₜ Circle × Circle)) :
    ∃ h : Circle × Circle ≃ₜ connectedComponentIn (TopManifold.boundary 3 X) x,
      ∀ a b, S.fibres.r (h a) (h b) ↔ a.1 = b.1 := by
  have : T2Space X := S.isOrientableManifold.t2Space
  let B : Set (Quotient S.fibres) := S.fibreMk '' TopManifold.boundary 3 X
  have hB : S.fibreMk ⁻¹' B = TopManifold.boundary 3 X := by
    refine Subset.antisymm ?_ (subset_preimage_image _ _)
    rintro y ⟨z, hz, hzy⟩
    exact S.mem_boundary_of_rel hz (S.fibreMk_eq_iff.1 hzy.symm)
  -- the component is the pullback of the boundary to a circle of fibres
  obtain ⟨γ, hγ, hFC⟩ := exists_circle_of_mem_boundary S hB hx
  let f : ℝ × ℝ → ↥B := fun z => γ (Circle.exp (2 * π * z.1))
  have hfc : Continuous f := hγ.continuous.comp (Circle.exp.continuous.comp (by fun_prop))
  have hfper : ∀ s t, f (s + 1, t) = f (s, t) := fun s t => by
    simp only [f]
    rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
  obtain ⟨J, P, hJ, hPc, hPp, hPJ, hPinj, hPsurj⟩ :=
    exists_twisted_param hfper (exists_isTrivialPullback_boundary S hB hfc)
  have hPF : ∀ q, (P q : X) ∈ connectedComponentIn (TopManifold.boundary 3 X) x := fun q =>
    (hFC _).2 ⟨_, (hPp q).symm⟩
  have hFP : ∀ y : connectedComponentIn (TopManifold.boundary 3 X) x,
      ∃ s v, (P ((s, 0), v) : X) = y := fun y => by
    have hyB : (y : X) ∈ S.fibreMk ⁻¹' B := hB.symm ▸ connectedComponentIn_subset _ _ y.2
    obtain ⟨u, hu⟩ := (hFC ⟨y, hyB⟩).1 y.2
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    obtain ⟨v, hv⟩ := hPsurj (s / (2 * π), 0) ⟨y, hyB⟩ (by
      simp only [f]
      rw [← hu]
      congr 2
      field_simp)
    exact ⟨_, v, congrArg Subtype.val hv⟩
  rcases hJ with rfl | rfl
  · exact exists_homeomorph_of_periodic_param S hγ.injective hPc hPp hPJ hPinj hPF hFP
  · exact (isEmpty_homeomorph_of_inverting_param S hγ.injective hPc hPp hPJ hPinj hPF hFP).elim
      hT.some

end NormalSurfaces.TorusFamily
