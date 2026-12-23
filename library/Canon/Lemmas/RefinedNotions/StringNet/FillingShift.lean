import Canon.Lemmas.BordismPresentation.StringNet.Marked.Local
import Canon.Lemmas.RefinedNotions.StringNet.Filling
import Canon.Lemmas.RefinedNotions.StringNet.KeptMaps
import Canon.Lemmas.Published5.StringNet.CollarMove

/-!
# Changes of the height on a surface with discs glued in

A change of the height on the collars of a surface with boundary, which moves nothing far up and far
down, is extended to the surface with discs glued to the boundary circles by fixing the marked
points. It keeps the class of every coloured graph under a function that is local off the marked
points.

## Main definitions

* `RefinedNotions.StringNet.fill`: a map of the surface with the collars as one of the filled surface.

## Main results

* `RefinedNotions.StringNet.keeps_heightMap`: changes of the height keep local functions.
* `RefinedNotions.StringNet.IsFilling.exists_markedMk_eq`: string nets with marked points.
-/

namespace RefinedNotions.StringNet

open CategoryTheory MonoidalCategory Set Function
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open Published5.StringNet
open scoped Manifold

universe w s t v u n

/-- The inverse of a piecewise-linear change of the height is one. -/
theorem hasPieces_symm {f : ℝ ≃o ℝ} (hf : HasPieces (0 < ·) f) : HasPieces (0 < ·) f.symm := by
  classical
  obtain ⟨P, hP, h⟩ := hf
  refine ⟨P.image fun p => (p.1⁻¹, -(p.2 / p.1)), fun q hq => ?_, fun y => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
    exact inv_pos.2 (hP p hp)
  · obtain ⟨p, hp, e⟩ := h (f.symm y)
    have h0 : p.1 ≠ 0 := (hP p hp).ne'
    refine ⟨_, Finset.mem_image_of_mem _ hp, ?_⟩
    rw [f.apply_symm_apply] at e
    field_simp
    linarith

section Fill

variable {S : Type s} {T : Type t} {ι : S → T}

open scoped Classical in
/-- A map of a part of a surface as one of the surface; the other points stay. -/
noncomputable def fill (ι : S → T) (g : S → S) (y : T) : T :=
  if h : ∃ x, ι x = y then ι (g h.choose) else y

theorem fill_apply (hι : Injective ι) (g : S → S) (x : S) : fill ι g (ι x) = ι (g x) := by
  have h : ∃ x', ι x' = ι x := ⟨x, rfl⟩
  rw [fill, dif_pos h, hι h.choose_spec]

theorem fill_of_notMem (g : S → S) {y : T} (hy : y ∉ range ι) : fill ι g y = y :=
  dif_neg fun ⟨x, hx⟩ => hy ⟨x, hx⟩

theorem fill_comp (hι : Injective ι) (g g' : S → S) : fill ι g ∘ fill ι g' = fill ι (g ∘ g') := by
  funext y
  by_cases hy : y ∈ range ι
  · obtain ⟨x, rfl⟩ := hy
    simp only [comp_apply, fill_apply hι]
  · simp only [comp_apply, fill_of_notMem _ hy]

theorem fill_id (hι : Injective ι) : fill ι id = id := by
  funext y
  by_cases hy : y ∈ range ι
  · obtain ⟨x, rfl⟩ := hy
    exact fill_apply hι _ x
  · exact fill_of_notMem _ hy

end Fill

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {T : Type t} [TopologicalSpace T] [ChartedSpace ℂ T] [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {A : Type} {c : Collars σ A} {τ : SurfaceOrientation T}
  {ι : S → T}

theorem fill_discMap (hι : IsSurfaceEmbedding σ τ ι) {U : Set S} {h : ℂ → S}
    (hd : IsEmbeddedDisc σ U h) (f : ℂ → ℂ) : fill ι (discMap h f) = discMap (ι ∘ h) f := by
  funext y
  by_cases hy : y ∈ (ι ∘ h) '' unitSquare
  · obtain ⟨z, hz, rfl⟩ := hy
    rw [discMap_apply (hι.disc hd) _ hz, comp_apply, fill_apply hι.injective, discMap_apply hd _ hz]
    rfl
  · rw [discMap_of_notMem hy]
    by_cases hy' : y ∈ range ι
    · obtain ⟨x, rfl⟩ := hy'
      rw [fill_apply hι.injective, discMap_of_notMem]
      rintro ⟨z, hz, rfl⟩
      exact hy ⟨z, hz, rfl⟩
    · exact fill_of_notMem _ hy'

omit [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] [TopologicalSpace T] [ChartedSpace ℂ T]
  [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))] in
theorem fill_extend_comp (hι : Injective ι) (f g : A → Cylinder → Cylinder) :
    fill ι (c.extend f) ∘ fill ι (c.extend g) = fill ι (c.extend fun a => f a ∘ g a) := by
  rw [fill_comp hι, c.extend_comp]

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {k : Type w} [Field k] [Linear k C] {N : Type n} [AddCommGroup N]
  [Module k N] {F : ColouredGraph C τ univ → N} {W : Set T}

section One

variable [DecidableEq A] (hC : IsUnitCentral C) (hι : IsSurfaceEmbedding σ τ ι) (hW : range ι ⊆ W)
  (hF : IsLocalIn k W F) (a : A) {f : ℝ ≃o ℝ} (hf : HasPieces (0 < ·) f) {s t : ℝ} (hs : 0 < s)
  (hst : s < t) (hid : ∀ y ∉ Icc s t, f y = y)

include hC hι hW hF hf hs hst hid

/-- A slide along one collar and its inverse keep a local function. -/
theorem keeps_slide (hle : ∀ y, y ≤ f y) {ρ : AddCircle (1 : ℝ) → ℝ} (hρ : IsCutoff ρ) :
    Keeps F (fill ι (c.extend (update (fun _ => id) a (cylinderSlide f ρ)))) ∧
      Keeps F (fill ι (c.extend (update (fun _ => id) a (cylinderSlide f ρ).symm))) := by
  obtain ⟨h, hd, g, hg, K, hK, hKU, hfix, e⟩ := c.exists_discMap_eq a hf hs hst hid hle hρ
  have key : Keeps F (fill ι (c.extend (update (fun _ => id) a (cylinderSlide f ρ)))) := by
    rw [← e, fill_discMap hι hd]
    exact keeps_discMap hC hF ((hι.disc hd).mono ((image_subset_range _ _).trans hW)) hg hK hKU hfix
  refine ⟨key, key.of_comp_eq_id ?_⟩
  rw [fill_extend_comp hι.injective, ← fill_id hι.injective, ← c.extend_id]
  refine congrArg (fun f => fill ι (c.extend f)) (funext fun b => ?_)
  by_cases hb : b = a
  · subst hb
    simp only [update_self]
    exact (cylinderSlide f ρ).self_comp_symm
  · simp only [update_of_ne hb, comp_id]

/-- A change of the height upwards on one collar keeps a local function. -/
theorem keeps_heightMap_up (hle : ∀ y, y ≤ f y) :
    Keeps F (fill ι (c.extend (update (fun _ => id) a (heightMap f)))) := by
  have hM : 0 ≤ t + 1 - s := by linarith
  have hfM : ∀ y, f y ≤ y + (t + 1 - s) := fun y => by
    by_cases hy : y ∈ Icc s t
    · have h1 : f (t + 1) = t + 1 := hid _ fun h => by linarith [h.2]
      have h2 : f y ≤ f (t + 1) := f.monotone (by linarith [hy.2])
      linarith [hy.1]
    · rw [hid y hy]
      linarith
  have h := fun {ρ} => keeps_slide (c := c) hC hι hW hF a hf hs hst hid hle (ρ := ρ)
  have key := (h (isCutoff_ramp hM (1 / 2))).1.comp
    ((h (isCutoff_min hM)).2.comp (h (isCutoff_ramp hM 0)).1)
  rw [fill_extend_comp hι.injective, fill_extend_comp hι.injective] at key
  convert key using 4 with b
  by_cases hb : b = a
  · subst hb
    simp only [update_self]
    exact funext fun x => (cylinderSlide_comp hM hfM x).symm
  · simp only [update_of_ne hb, comp_id]

/-- A change of the height on one collar keeps a local function. -/
theorem keeps_heightMap_one :
    Keeps F (fill ι (c.extend (update (fun _ => id) a (heightMap f)))) := by
  -- the parts of the change that go upwards and downwards
  set u := maxIso f (OrderIso.refl ℝ)
  set d := maxIso f.symm (OrderIso.refl ℝ)
  have hu : ∀ y, u y = max (f y) y := fun y => rfl
  have hd : ∀ y, d y = max (f.symm y) y := fun y => rfl
  have hid' : ∀ y ∉ Icc s t, f.symm y = y := fun y hy => f.symm_apply_eq.2 (hid y hy).symm
  have h := fun {f} hf => keeps_heightMap_up (c := c) hC hι hW hF a (f := f) hf hs hst
  have h1 := h (f := u) (hf.max hasPieces_refl) (fun y hy => by rw [hu, hid y hy, max_self])
    fun y => le_max_right _ _
  have h2 := h (f := d) ((hasPieces_symm hf).max hasPieces_refl)
    (fun y hy => by rw [hd, hid' y hy, max_self]) fun y => le_max_right _ _
  have h3 := h2.of_comp_eq_id (ψ := fill ι (c.extend (update (fun _ => id) a (heightMap d.symm)))) (by
    rw [fill_extend_comp hι.injective, ← fill_id hι.injective, ← c.extend_id]
    refine congrArg (fun f => fill ι (c.extend f)) (funext fun b => ?_)
    by_cases hb : b = a
    · subst hb
      simp only [update_self]
      exact (heightMap d).self_comp_symm
    · simp only [update_of_ne hb, comp_id])
  have key := h1.comp h3
  rw [fill_extend_comp hι.injective] at key
  convert key using 4 with b
  by_cases hb : b = a
  · subst hb
    simp only [update_self]
    refine funext fun x => Prod.ext rfl ?_
    change f x.2 = u (min (f x.2) x.2)
    rw [hu]
    rcases le_total (f x.2) x.2 with h' | h'
    · rw [min_eq_left h', max_eq_right (f.monotone h')]
    · rw [min_eq_right h', max_eq_left h']
  · simp only [update_of_ne hb, comp_id]

end One

/-- A change of the height above the boundary circles keeps a local function. -/
theorem keeps_heightMap_of_pos [Finite A] (hC : IsUnitCentral C) (hι : IsSurfaceEmbedding σ τ ι)
    (hW : range ι ⊆ W) (hF : IsLocalIn k W F) {f : A → ℝ ≃o ℝ}
    (hf : ∀ a, HasPieces (0 < ·) (f a)) {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (hid : ∀ a, ∀ y ∉ Icc s t, f a y = y) :
    Keeps F (fill ι (c.extend fun a => heightMap (f a))) := by
  classical
  have := Fintype.ofFinite A
  suffices h : ∀ s : Finset A,
      Keeps F (fill ι (c.extend fun a => if a ∈ s then heightMap (f a) else id)) by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa [c.extend_id, fill_id hι.injective] using keeps_id
  | insert a s has ih =>
    have key := (keeps_heightMap_one (c := c) hC hι hW hF a (hf a) hs hst (hid a)).comp ih
    rw [fill_extend_comp hι.injective] at key
    convert key using 4 with b
    by_cases hb : b = a
    · subst hb
      simp [has]
    · simp [hb]

/-- The collars of the surface with boundary circles at a lower height. -/
noncomputable def lowered (c : Collars σ A) {m : ℝ} (hm : m ≤ 0) : Collars σ A where
  map a := c.map a ∘ heightMap (OrderIso.addRight m)
  isSurfaceEmbedding a := (c.isSurfaceEmbedding a).comp
    (isSurfaceEmbedding_heightMap (.of_affine (α := 1) (β := m) one_pos fun y => by simp))
  disjoint a b hab := (c.disjoint hab).mono (range_comp_subset_range _ _)
    (range_comp_subset_range _ _)
  isClosed := by
    convert c.isClosed.sdiff (isOpen_iUnion fun a =>
      (c.isSurfaceEmbedding a).isOpenMap {x | m < x.2} (isOpen_lt continuous_const continuous_snd))
      using 1
    refine Subset.antisymm (iUnion_subset fun a => ?_) fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩
      have hx : x.2 ≤ 0 := hx
      refine ⟨mem_iUnion.2 ⟨a, _, add_nonpos hx hm, rfl⟩, fun h => ?_⟩
      obtain ⟨b, z, hz, e⟩ := mem_iUnion.1 h
      obtain ⟨-, rfl⟩ := c.eq_of_map_eq e
      exact not_lt.2 (add_le_of_nonpos_left hx) (show m < x.2 + m from hz)
    · obtain ⟨hy, h⟩ := hy
      obtain ⟨a, x, hx, rfl⟩ := mem_iUnion.1 hy
      have hx' : x.2 ≤ m := not_lt.1 fun h' => h (mem_iUnion.2 ⟨a, x, h', rfl⟩)
      exact mem_iUnion.2 ⟨a, (x.1, x.2 - m), sub_nonpos.2 hx',
        congrArg (c.map a) (Prod.ext rfl (sub_add_cancel _ _))⟩

omit [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- A change of the height fixes the points off the collars and those at the heights that it
fixes. -/
theorem fill_heightMap_of_notMem (hι : IsSurfaceEmbedding σ τ ι) {f : A → ℝ ≃o ℝ} {s t : ℝ}
    (hid : ∀ a, ∀ y ∉ Icc s t, f a y = y) {y : T}
    (hy : y ∉ ι '' ⋃ a, c.map a '' {x | x.2 ∈ Icc s t}) :
    fill ι (c.extend fun a => heightMap (f a)) y = y := by
  by_cases hy' : y ∈ range ι
  · obtain ⟨x, rfl⟩ := hy'
    rw [fill_apply hι.injective]
    rcases c.exists_or_forall x with ⟨a, z, rfl⟩ | hx
    · rw [c.extend_map]
      exact congrArg (ι ∘ c.map a) (Prod.ext rfl (hid a _ fun hz =>
        hy ⟨_, mem_iUnion.2 ⟨a, z, hz, rfl⟩, rfl⟩))
    · rw [c.extend_of_forall _ hx]
  · exact fill_of_notMem _ hy'

theorem lowered_extend {m : ℝ} (hm : m ≤ 0) (f : A → ℝ ≃o ℝ) :
    (lowered c hm).extend (fun a => heightMap ((OrderIso.addRight m).trans
      ((f a).trans (OrderIso.addRight m).symm))) = c.extend fun a => heightMap (f a) := by
  funext x
  rcases c.exists_or_forall x with ⟨a, y, rfl⟩ | hx
  · obtain ⟨y, rfl⟩ := (heightMap (OrderIso.addRight m)).surjective y
    rw [c.extend_map]
    refine ((lowered c hm).extend_map _ a y).trans (congrArg (c.map a) (Prod.ext rfl ?_))
    exact (OrderIso.addRight m).apply_symm_apply _
  · rw [c.extend_of_forall _ hx]
    exact (lowered c hm).extend_of_forall _ fun a h => hx a (range_comp_subset_range _ _ h)

/-- **A change of the height keeps every local function.** -/
theorem keeps_heightMap [Finite A] (hC : IsUnitCentral C) (hι : IsSurfaceEmbedding σ τ ι)
    (hW : range ι ⊆ W) (hF : IsLocalIn k W F) {f : A → ℝ ≃o ℝ}
    (hf : ∀ a, HasPieces (0 < ·) (f a)) {s t : ℝ} (hid : ∀ a, ∀ y ∉ Icc s t, f a y = y) :
    Keeps F (fill ι (c.extend fun a => heightMap (f a))) := by
  have hm : min 0 (s - 1) ≤ 0 := min_le_left _ _
  have hm' : min 0 (s - 1) ≤ s - 1 := min_le_right _ _
  set m := min 0 (s - 1)
  rw [← lowered_extend hm]
  refine keeps_heightMap_of_pos hC hι hW hF (s := s - m) (t := max (s - m) (t - m) + 1)
    (fun a => ?_) (by linarith) (by linarith [le_max_left (s - m) (t - m)]) fun a y hy => ?_
  · refine HasPieces.comp (P := (0 < ·)) (Q := (0 < ·)) (f := (OrderIso.addRight m).symm)
      (g := fun y => f a (y + m)) (.of_affine (α := 1) (β := -m) one_pos fun y => ?_)
      ((hf a).comp (Q := (0 < ·)) (g := fun y => y + m)
        (.of_affine (α := 1) (β := m) one_pos fun y => by ring) fun _ _ => mul_pos)
      fun _ _ => mul_pos
    exact (OrderIso.symm_apply_eq _).2 (by simp)
  · refine (OrderIso.addRight m).symm_apply_eq.2 (hid a (y + m) fun h => hy ⟨?_, ?_⟩)
    · linarith [h.1]
    · linarith [h.2, le_max_right (s - m) (t - m)]

namespace IsFilling

variable [Finite A] {h : A → ℂ → T}

/-- **A change of the height keeps the class of a graph with marked points.** -/
theorem exists_markedMk_eq (H : IsFilling c τ ι h) (hC : IsUnitCentral C) {f : A → ℝ ≃o ℝ}
    (hf : ∀ a, HasPieces (0 < ·) (f a)) {s t : ℝ} (hid : ∀ a, ∀ y ∉ Icc s t, f a y = y)
    {v : A → ℝ → T} (hv : ∀ a, v a 0 = h a squareCentre) {V : A → C}
    (G : MarkedGraph τ (range fun a => v a 0) v V) :
    ∃ G' : MarkedGraph τ (range fun a => v a 0) v V,
      G'.1.toGraphData = mapData (fill ι (c.extend fun a => heightMap (f a))) G.1.toGraphData ∧
        markedMk k G' = markedMk k G := by
  have := τ.t2Space
  have hP : (range fun a => v a 0) = range fun a => h a squareCentre := by simp_rw [hv]
  obtain ⟨φ, hφ, e, he⟩ := keeps_heightMap (c := c) hC H.isSurfaceEmbedding
    (H.range_eq.trans (congrArg compl hP.symm)).subset
    (isLocalIn_markedClass (k := k) (V := V) (finite_range _) fun a => mem_range_self a) hf hid
  set K := ι '' ⋃ a, c.map a '' {x | x.2 ∈ Icc s t}
  have hK : IsClosed K := ((isCompact_iUnion fun a => (isCompact_annulus s t).image
    (c.isSurfaceEmbedding a).continuous).image H.isSurfaceEmbedding.continuous).isClosed
  have hfix : ∀ x ∉ K, φ x = x := fun x hx => e ▸ fill_heightMap_of_notMem H.isSurfaceEmbedding hid hx
  have hG := G.2.of_agreeOutside (fun a => mem_range_self a) hK (disjoint_left.2 ?_)
    (G' := mapGraph hφ (mapsTo_univ _ _) G.1)
    (BordismPresentation.StringNets.agreeOutside_mapData G.1 hK hfix
      (mem_iff_of_fix φ.injective hfix Subset.rfl))
  · refine ⟨⟨_, hG⟩, e ▸ rfl, ?_⟩
    rw [← markedClass_of_isMarkedGraph, ← markedClass_of_isMarkedGraph]
    exact he G.1
  · rintro _ ⟨x, -, rfl⟩ ⟨a, ha⟩
    exact H.apply_ne x a (ha.symm.trans (hv a))

end IsFilling

end RefinedNotions.StringNet
