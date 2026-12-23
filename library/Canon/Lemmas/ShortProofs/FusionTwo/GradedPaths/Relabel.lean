import Canon.HigherFusion.FusionTwo.Classification.WeakEquivalence
import Canon.Lemmas.ShortProofs.FusionTwo.GradedPaths.UnitEnd

/-!
# Relabelling the steps of paths

An injective map of the labels of steps gives a strict endofunctor of graded 2-vector spaces
which fixes the objects.  It is a weak equivalence, the cells sending each relabelled loop back to
the loop compare it with the identity on the endomorphisms of the unit, so it is a morphism over
them, and it is an isomorphism only for a bijective map.

## Main definitions

* `ShortProofs.GradedPaths.relabelGray`: the strict functor.
* `ShortProofs.GradedPaths.relabelHom`: the morphism over the endomorphisms of the unit.

## Main results

* `ShortProofs.GradedPaths.isWeakEquivalence_relabelGray`: it is a weak equivalence.
* `ShortProofs.GradedPaths.relabelGray_ne_id`: it is not the identity for a non-identity map.
* `ShortProofs.GradedPaths.not_isIso_relabelGray`: it is no isomorphism for a map that is not
  surjective.
-/

open CategoryTheory Bicategory HigherFusion
open scoped Classical

noncomputable section

namespace ShortProofs.GradedPaths

variable {k M : Type}

/-- A path with the label of every step moved by `σ`. -/
def relab (σ : ℕ → ℕ) (x : Path M) : Path M := (x.1, x.2.map fun s => (σ s.1, s.2))

/-- A path with the labels of its steps moved back along `σ`. -/
abbrev back (σ : ℕ → ℕ) : Path M → Path M := relab (Function.invFun σ)

variable (σ : ℕ ↪ ℕ)

theorem back_relab (x : Path M) : back σ (relab σ x) = x := by
  simp [back, relab, Function.comp_def, Function.leftInverse_invFun σ.injective _]

theorem relab_injective : Function.Injective (relab σ : Path M → Path M) :=
  Function.LeftInverse.injective (back_relab σ)

theorem tip_map_relab (i : Vertex M) (w : List (ℕ × Vertex M)) :
    tip i (w.map fun s => (σ s.1, s.2)) = tip i w := by
  induction w generalizing i with
  | nil => rfl
  | cons s w ih => exact ih s.2

theorem tip_relab (x : Path M) : tip (relab σ x).1 (relab σ x).2 = tip x.1 x.2 :=
  tip_map_relab σ x.1 x.2

theorem head_relab (n : ℕ) (x : Path M) : head n (relab σ x) = relab σ (head n x) := by
  simp [head, relab, List.map_take]

theorem rest_relab (n : ℕ) (x : Path M) : rest n (relab σ x) = relab σ (rest n x) := by
  simp [rest, relab, ← List.map_take, ← List.map_drop, tip_map_relab]

theorem join_relab (p q : Path M) : join (relab σ p) (relab σ q) = relab σ (join p q) := by
  simp [join, relab]

theorem push_relab (a : Vertex M → Vertex M) (x : Path M) :
    push a (relab σ x) = relab σ (push a x) := by
  simp [push, relab, Function.comp_def]

variable [Monoid M] {X Y Z : Space k M}

/-- A 1-morphism with its steps relabelled. -/
def relabSpan (f : X ⟶ Y) : X ⟶ Y where
  steps := f.steps
  paths := f.paths.image (relab σ)
  length_eq := by
    simp only [Finset.mem_image]
    rintro _ ⟨x, hx, rfl⟩
    simp [relab, f.length_eq x hx]
  src_mem := by
    simp only [Finset.mem_image]
    rintro _ ⟨x, hx, rfl⟩
    exact f.src_mem x hx
  tgt_mem := by
    simp only [Finset.mem_image]
    rintro _ ⟨x, hx, rfl⟩
    rw [tip_relab]
    exact f.tgt_mem x hx
  deg_eq := by
    simp only [Finset.mem_image]
    rintro _ ⟨x, hx, rfl⟩
    rw [tip_relab]
    exact f.deg_eq x hx

theorem mem_relabSpan {f : X ⟶ Y} {x : Path M} :
    x ∈ (relabSpan σ f).paths ↔ ∃ q ∈ f.paths, relab σ q = x :=
  Finset.mem_image

theorem relab_mem {f : X ⟶ Y} {x : Path M} (hx : x ∈ f.paths) :
    relab σ x ∈ (relabSpan σ f).paths :=
  Finset.mem_image_of_mem _ hx

theorem relabSpan_id (X : Space k M) : relabSpan σ (𝟙 X) = 𝟙 X := by
  refine Span.ext rfl (Finset.ext fun x => (mem_relabSpan σ).trans ⟨?_, fun h => ?_⟩)
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨h₁, h₂⟩ := mem_id.1 hq
    exact mem_id.2 ⟨h₁, by simp [relab, h₂]⟩
  · exact ⟨x, h, Prod.ext rfl (by simp [relab, (mem_id.1 h).2])⟩

theorem relabSpan_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    relabSpan σ (f ≫ g) = relabSpan σ f ≫ relabSpan σ g := by
  refine Span.ext rfl (Finset.ext fun x => (mem_relabSpan σ).trans ?_)
  rw [mem_comp]
  change _ ↔ head f.steps x ∈ _ ∧ rest f.steps x ∈ _
  rw [mem_relabSpan, mem_relabSpan]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨⟨_, (mem_comp.1 hw).1, (head_relab σ _ w).symm⟩,
      _, (mem_comp.1 hw).2, (rest_relab σ _ w).symm⟩
  · rintro ⟨⟨p, hp, e⟩, q, hq, e'⟩
    have hm : tip p.1 p.2 = q.1 := by
      rw [← tip_relab σ p, e]
      exact congrArg Prod.fst e'.symm
    exact ⟨join p q, join_mem_comp hp hq hm,
      by rw [← join_relab, e, e', join_head_rest]⟩

variable [Field k]

/-- A 2-morphism between the relabelled 1-morphisms, with the same entries. -/
def relabCell {f g : X ⟶ Y} (η : f ⟶ g) : relabSpan σ f ⟶ relabSpan σ g :=
  ⟨fun x y => if relab σ (back σ x) = x ∧ relab σ (back σ y) = y then
      mat η (back σ x) (back σ y) else 0, fun x y h => by
    obtain ⟨⟨ex, ey⟩, h⟩ := ite_ne_right_iff.1 h
    obtain ⟨h₁, h₂, e₁, e₂⟩ := mat_supp η h
    refine ⟨ex ▸ relab_mem σ h₁, ey ▸ relab_mem σ h₂, e₁, ?_⟩
    rw [← ex, ← ey, tip_relab, tip_relab, e₂]⟩

theorem mat_relabCell {f g : X ⟶ Y} (η : f ⟶ g) (x y : Path M) :
    mat (relabCell σ η) (relab σ x) (relab σ y) = mat η x y := by
  change (if relab σ (back σ (relab σ x)) = relab σ x ∧ relab σ (back σ (relab σ y)) = relab σ y
    then mat η (back σ (relab σ x)) (back σ (relab σ y)) else 0) = _
  rw [back_relab, back_relab, if_pos ⟨rfl, rfl⟩]

/-- Equality of 2-morphisms between relabelled 1-morphisms, checked on relabelled paths. -/
theorem relab_ext {f g : X ⟶ Y} {η θ : relabSpan σ f ⟶ relabSpan σ g}
    (h : ∀ p ∈ f.paths, ∀ q ∈ g.paths,
      mat η (relab σ p) (relab σ q) = mat θ (relab σ p) (relab σ q)) : η = θ :=
  cell_ext_mem fun x hx y hy => by
    obtain ⟨p, hp, rfl⟩ := (mem_relabSpan σ).1 hx
    obtain ⟨q, hq, rfl⟩ := (mem_relabSpan σ).1 hy
    exact h p hp q hq

/-- Relabelling carries sent paths to sent paths. -/
theorem Sends.relab {f g : X ⟶ Y} {η : f ⟶ g} {x y : Path M} (h : Sends η x y) :
    Sends (relabCell σ η) (GradedPaths.relab σ x) (GradedPaths.relab σ y) := fun z => by
  by_cases hz : z ∈ (relabSpan σ g).paths
  · obtain ⟨q, hq, rfl⟩ := (mem_relabSpan σ).1 hz
    rw [mat_relabCell, h]
    exact if_congr (relab_injective σ).eq_iff.symm rfl rfl
  · rw [show mat (relabCell σ η) (GradedPaths.relab σ x) z = 0 from
      Cell.mat_eq_zero_right _ _ hz, if_neg]
    rintro rfl
    exact hz (relab_mem σ h.mem.2.1)

variable (X Y) in
/-- The functor on a category of 1-morphisms. -/
def relabFunctor : (X ⟶ Y) ⥤ (X ⟶ Y) where
  obj f := relabSpan σ f
  map η := relabCell σ η
  map_id f := relab_ext σ fun p hp q _ => by
    rw [mat_relabCell, mat_id, mat_id]
    exact if_congr (and_congr (relab_injective σ).eq_iff.symm
      (iff_of_true hp (relab_mem σ hp))) rfl rfl
  map_comp {f g h} η θ := relab_ext σ fun p hp q hq => by
    rw [mat_relabCell, mat_comp, mat_comp]
    change _ = ∑ z ∈ g.paths.image (relab σ), _
    rw [Finset.sum_image fun a _ b _ e => relab_injective σ e]
    exact Finset.sum_congr rfl fun z _ => by rw [mat_relabCell, mat_relabCell]

/-- Relabelling as a strict linear 2-functor. -/
def relabTwoFun : LinearTwoFun (twoCat k M) (twoCat k M) id where
  map X Y := relabFunctor σ X Y
  linear X Y := ⟨⟨fun {_ _ _ _} => relab_ext σ fun p _ q _ => by
      change mat (relabCell σ _) _ _ = mat (relabCell σ _) _ _ + mat (relabCell σ _) _ _
      rw [mat_relabCell, mat_relabCell, mat_relabCell, mat_add]⟩,
    ⟨fun η c => relab_ext σ fun p _ q _ => by
      change mat (relabCell σ _) _ _ = c * mat (relabCell σ η) _ _
      rw [mat_relabCell, mat_relabCell, mat_smul]⟩⟩
  map_id X := relabSpan_id σ X
  map_comp f g := relabSpan_comp σ f g
  map_whiskerLeft {X Y Z} f {g h} θ := relab_ext σ fun p hp q hq => by
    refine Eq.trans ?_
      (congrFun (congrFun ((mat_eqToHom_comp _ _).trans (mat_comp_eqToHom _ _)).symm _) _)
    change mat (relabCell σ (wLeft f θ)) _ _ =
      mat (wLeft (relabSpan σ f) (relabCell σ θ)) _ _
    rw [mat_relabCell, mat_wLeft, mat_wLeft]
    change _ = if head f.steps _ = head f.steps _ ∧ head f.steps _ ∈ _ then
      mat (relabCell σ θ) (rest f.steps _) (rest f.steps _) else 0
    simp only [head_relab, rest_relab, mat_relabCell]
    exact if_congr (and_congr (relab_injective σ).eq_iff.symm
      (iff_of_true (mem_comp.1 hp).1 (relab_mem σ (mem_comp.1 hp).1))) rfl rfl
  map_whiskerRight {X Y Z} {f g} η i := relab_ext σ fun p hp q hq => by
    refine Eq.trans ?_
      (congrFun (congrFun ((mat_eqToHom_comp _ _).trans (mat_comp_eqToHom _ _)).symm _) _)
    change mat (relabCell σ (wRight η i)) _ _ =
      mat (wRight (relabCell σ η) (relabSpan σ i)) _ _
    rw [mat_relabCell, mat_wRight, mat_wRight]
    change _ = if rest f.steps _ = rest g.steps _ ∧ rest f.steps _ ∈ _ then
      mat (relabCell σ η) (head f.steps _) (head g.steps _) else 0
    simp only [rest_relab, head_relab, mat_relabCell]
    exact if_congr (and_congr (relab_injective σ).eq_iff.symm
      (iff_of_true (mem_comp.1 hp).2 (relab_mem σ (mem_comp.1 hp).2))) rfl rfl

theorem relabSpan_span (S : Spread k M) (f : X ⟶ Y) :
    relabSpan σ (S.span f) = S.span (relabSpan σ f) := by
  refine Span.ext rfl (Finset.ext fun x => ?_)
  rw [mem_relabSpan, Spread.mem_span]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨p, hp, q, hq, rfl⟩ := S.mem_span.1 hw
    exact ⟨p, hp, relab σ q, relab_mem σ hq, push_relab σ _ q⟩
  · rintro ⟨p, hp, q, hq, rfl⟩
    obtain ⟨r, hr, rfl⟩ := (mem_relabSpan σ).1 hq
    exact ⟨_, S.push_mem hp hr, (push_relab σ _ r).symm⟩

/-- Relabelling commutes with spreading. -/
theorem spread_relabFunctor (S : Spread k M) (X Y : Space k M) :
    HEq (S.functor X Y ⋙ relabFunctor σ (S.obj X) (S.obj Y))
      (relabFunctor σ X Y ⋙ S.functor X Y) := by
  refine functor_heq rfl rfl (fun _ => rfl)
    (fun f => congrArg Span.paths (relabSpan_span σ S f)) fun {f g} η => ?_
  funext u v
  change mat (relabCell σ (S.cell η)) u v = mat (S.cell (relabCell σ η)) u v
  by_cases hu : u ∈ (S.span (relabSpan σ f)).paths
  · by_cases hv : v ∈ (S.span (relabSpan σ g)).paths
    · obtain ⟨p, hp, _, hq, rfl⟩ := S.mem_span.1 hu
      obtain ⟨p', hp', _, hr, rfl⟩ := S.mem_span.1 hv
      obtain ⟨q', hq', rfl⟩ := (mem_relabSpan σ).1 hq
      obtain ⟨r', hr', rfl⟩ := (mem_relabSpan σ).1 hr
      rw [S.mat_cell _ hp hp' (relab_mem σ hq') (relab_mem σ hr'), mat_relabCell, push_relab,
        push_relab, mat_relabCell, S.mat_cell η hp hp' hq' hr']
    · refine (Cell.mat_eq_zero_right (relabCell σ (S.cell η)) u fun h => hv ?_).trans
        (Cell.mat_eq_zero_right (S.cell (relabCell σ η)) u hv).symm
      rwa [← relabSpan_span]
  · refine (Cell.mat_eq_zero_left (relabCell σ (S.cell η)) (fun h => hu ?_) _).trans
      (Cell.mat_eq_zero_left (S.cell (relabCell σ η)) hu v).symm
    rwa [← relabSpan_span]

/-- Relabelling preserves the interchange. -/
theorem relab_interchange {a a' b b' : Space k M} (f : a ⟶ a') (g : b ⟶ b') :
    HEq (relabCell σ (interchange f g).hom)
      (interchange (relabSpan σ f) (relabSpan σ g)).hom := by
  refine heq_of_sends rfl rfl ?_ ?_ ?_ ?_ fun x hx => ?_
  · rfl
  · exact congrArg Span.paths ((relabSpan_comp σ _ _).trans
      (congrArg₂ (· ≫ ·) (relabSpan_span σ (rightSpread b) f)
        (relabSpan_span σ (leftSpread a') g)))
  · rfl
  · exact congrArg Span.paths ((relabSpan_comp σ _ _).trans
      (congrArg₂ (· ≫ ·) (relabSpan_span σ (leftSpread a) g)
        (relabSpan_span σ (rightSpread b') f)))
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨⟨p, r⟩, hi, rfl⟩ := (mem_sourceSpan f g).1 hy
    obtain ⟨hp, hr⟩ := Finset.mem_product.1 hi
    refine ⟨_, (sends_interchange f g hp hr).relab σ, ?_⟩
    have h := sends_interchange (relabSpan σ f) (relabSpan σ g) (relab_mem σ hp) (relab_mem σ hr)
    simp only [firstThen, secondThen, pushL, pushR, push_relab, tip_relab, join_relab] at h ⊢
    exact h

variable (k M) in
/-- Relabelling as a strict functor of linear Gray monoids. -/
def relabelGray : gray k M ⟶ gray k M where
  obj _ _ := id
  fn _ _ := relabTwoFun σ
  obj_unit _ := rfl
  obj_tensor _ _ := rfl
  fn_left {_ _ _} a x y := spread_relabFunctor σ (leftSpread a) x y
  fn_right {_ _ _} b x y := spread_relabFunctor σ (rightSpread b) x y
  fn_interchange f g := relab_interchange σ f g

/-- The comparison of a relabelled 1-morphism with it. -/
def unrelab (z : X ⟶ Y) : relabSpan σ z ≅ z where
  hom := swapCell z.paths (relab σ) id (fun _ h => relab_mem σ h) (fun _ h => h)
    (fun _ _ => rfl) (fun x _ => tip_relab σ x)
  inv := swapCell z.paths id (relab σ) (fun _ h => h) (fun _ h => relab_mem σ h)
    (fun _ _ => rfl) (fun x _ => (tip_relab σ x).symm)
  hom_inv_id := eq_of_sends fun w hw => by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hw
    exact ⟨_, (sends_swapCell (relab_injective σ).injOn hq).comp
      (sends_swapCell Function.injective_id.injOn hq), sends_eqToHom rfl hw⟩
  inv_hom_id := eq_of_sends fun q hq =>
    ⟨_, (sends_swapCell Function.injective_id.injOn hq).comp
      (sends_swapCell (relab_injective σ).injOn hq), sends_eqToHom rfl hq⟩

variable (X Y) in
/-- Relabelling is an equivalence on each category of 1-morphisms. -/
theorem isEquivalence_relabFunctor : (relabFunctor σ X Y).IsEquivalence where
  faithful := ⟨fun {f g} η θ h => cell_ext fun x y => by
    have e := congrArg (fun t => mat t (relab σ x) (relab σ y)) h
    change mat (relabCell σ η) _ _ = mat (relabCell σ θ) _ _ at e
    rwa [mat_relabCell, mat_relabCell] at e⟩
  full := ⟨fun {f g} θ => by
    refine ⟨⟨fun x y => mat θ (relab σ x) (relab σ y), fun x y h => ?_⟩,
      relab_ext σ fun p _ q _ => mat_relabCell σ _ p q⟩
    obtain ⟨h₁, h₂, e₁, e₂⟩ := mat_supp θ h
    rw [tip_relab, tip_relab] at e₂
    obtain ⟨p, hp, ep⟩ := (mem_relabSpan σ).1 h₁
    obtain ⟨q, hq, eq'⟩ := (mem_relabSpan σ).1 h₂
    exact ⟨relab_injective σ ep ▸ hp, relab_injective σ eq' ▸ hq, e₁, e₂⟩⟩
  essSurj := ⟨fun g => ⟨g, ⟨unrelab σ g⟩⟩⟩

/-- Relabelling is a weak equivalence. -/
theorem isWeakEquivalence_relabelGray :
    LinearGrayCat.Functor.IsWeakEquivalence (relabelGray k M σ) where
  isEquivalence _ _ X Y := isEquivalence_relabFunctor σ X Y
  generates i j := ((gray k M).hom i j).generates_id

section Loops

variable {z z' : unitSpace k M ⟶ unitSpace k M}

theorem sends_unrelab {q : Path M} (hq : q ∈ z.paths) :
    Sends (unrelab σ z).hom (relab σ q) q := by
  unfold unrelab
  dsimp only
  exact sends_swapCell (relab_injective σ).injOn hq

/-- The comparison is natural. -/
theorem unrelab_natural (η : z ⟶ z') :
    relabCell σ η ≫ (unrelab σ z').hom = (unrelab σ z).hom ≫ η :=
  cell_ext_mem fun u hu v hv => by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hu
    rw [mat_comp_of_sends (sends_unrelab σ hq)]
    refine Eq.trans (b := mat (relabCell σ η) (relab σ q) (relab σ v)) ?_ ?_
    · unfold unrelab
      dsimp only
      exact mat_comp_swapCell Function.injective_id.injOn hv (relabCell σ η) (relab σ q)
    rw [mat_relabCell]

/-- The image of a sent pair beside an object, on the left. -/
theorem Sends.actL {x : Space k M} {η : z ⟶ z'} {p : Vertex M} {u v : Path M} (hp : p ∈ x.pts)
    (h : Sends η u v) :
    Sends ((LinearTwoCat.castEnd (B := twoCat k M) (tensor_unit x)).map ((leftSpread x).cell η))
      (pushL p u) (pushL p v) := fun w => by
  rw [mat_castEnd]
  exact h.spread (leftSpread x) hp w

/-- The image of a sent pair beside an object, on the right. -/
theorem Sends.actR {x : Space k M} {η : z ⟶ z'} {p : Vertex M} {u v : Path M} (hp : p ∈ x.pts)
    (h : Sends η u v) :
    Sends ((LinearTwoCat.castEnd (B := twoCat k M) (unit_tensor x)).map ((rightSpread x).cell η))
      (pushR p u) (pushR p v) := fun w => by
  rw [mat_castEnd]
  exact h.spread (rightSpread x) hp w

/-- The comparison respects passing an object. -/
theorem unrelab_pass (z : unitSpace k M ⟶ unitSpace k M) (x : Space k M)
    (e₁ : relabSpan σ (GradedPaths.actL x z) = GradedPaths.actL x (relabSpan σ z))
    (e₂ : relabSpan σ (GradedPaths.actR x z) = GradedPaths.actR x (relabSpan σ z)) :
    relabCell σ (pass z x).hom ≫ eqToHom e₁ ≫
        (LinearTwoCat.castEnd (B := twoCat k M) (tensor_unit x)).map
          ((leftSpread x).cell (unrelab σ z).hom) =
      eqToHom e₂ ≫ (LinearTwoCat.castEnd (B := twoCat k M) (unit_tensor x)).map
          ((rightSpread x).cell (unrelab σ z).hom) ≫ (pass z x).hom :=
  eq_of_sends fun w hw => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨p, hp, q, hq, rfl⟩ := mem_actR.1 hu
    have h₁ := (sends_pass hp hq).relab σ
    have h₂ := (sends_unrelab σ hq).actL hp
    have h₃ := (sends_unrelab σ hq).actR hp
    simp only [pushL, pushR, push_relab] at h₂ h₃
    exact ⟨_, h₁.comp ((sends_eqToHom e₁ h₁.mem.2.1).comp h₂),
      (sends_eqToHom e₂ hw).comp (h₃.comp (sends_pass hp hq))⟩

end Loops

variable (k M) in
/-- On the endomorphisms of the unit relabelling is isomorphic to the identity. -/
def relabelEndIso (i : Fin 1) :
    (unitCentral k M).fn i ⋙ (relabelGray k M σ).endMap i ≅ (unitCentral k M).fn i :=
  NatIso.ofComponents (fun z => unrelab σ z) fun η => unrelab_natural σ η

/-- The comparison of the empty loop is the identity. -/
theorem unrelab_id (e : 𝟙 (unitSpace k M) = relabSpan σ (𝟙 (unitSpace k M))) :
    eqToHom e ≫ (unrelab σ (𝟙 (unitSpace k M))).hom = 𝟙 (𝟙 (unitSpace k M)) :=
  eq_of_sends fun w hw => by
    have hw' : relab σ w = w := Prod.ext rfl (by simp [relab, (mem_id.1 hw).2])
    have h := sends_unrelab σ (z := 𝟙 (unitSpace k M)) hw
    rw [hw'] at h
    exact ⟨w, (sends_eqToHom e hw).comp h, sends_eqToHom rfl hw⟩

/-- The comparison of a composite loop is the composite of the comparisons. -/
theorem unrelab_comp (a b : unitSpace k M ⟶ unitSpace k M)
    (e : relabSpan σ a ≫ relabSpan σ b = relabSpan σ (a ≫ b)) :
    eqToHom e ≫ (unrelab σ (a ≫ b)).hom =
      (unrelab σ a).hom ▷ relabSpan σ b ≫ a ◁ (unrelab σ b).hom :=
  eq_of_sends fun w hw => by
    obtain ⟨u, hu, v, hv, hm, rfl⟩ := exists_join hw
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hv
    have hm' : tip q.1 q.2 = q'.1 := (tip_relab σ q).symm.trans hm
    have h := sends_unrelab σ (z := a ≫ b) (join_mem_comp hq hq' hm')
    rw [← join_relab] at h
    exact ⟨_, (sends_eqToHom e hw).comp h,
      ((sends_unrelab σ hq).wRight (relab_mem σ hq') hm).comp
        ((sends_unrelab σ hq').wLeft hq hm')⟩

/-- An identity in the middle of an equation can be dropped. -/
theorem absorb_middle {C : Type*} [Category C] {A B : C} {c : A ⟶ B} {m : B ⟶ B} {u : B ⟶ A}
    (hm : m = 𝟙 B) (h : c ≫ u = 𝟙 A) : (c ≫ m) ≫ u = 𝟙 A := by
  rw [hm, Category.comp_id, h]

/-- Identities in the middle and at the end of an equation can be dropped. -/
theorem absorb_middle_end {C : Type*} [Category C] {A B D : C} {c : A ⟶ B} {m : B ⟶ B}
    {u : B ⟶ D} {v : A ⟶ D} {n : D ⟶ D} (hm : m = 𝟙 B) (hn : n = 𝟙 D) (h : c ≫ u = v) :
    (c ≫ m) ≫ u = v ≫ n := by
  rw [hm, hn, Category.comp_id, Category.comp_id, h]

/-- The comparison on the endomorphisms of the unit is monoidal. -/
theorem isMonoidal_relabelEndIso (i : Fin 1) :
    NatTrans.IsMonoidal (relabelEndIso k M σ i).hom where
  unit := absorb_middle (((relabelGray k M σ).endMap i).map_id _) (unrelab_id σ (relabSpan_id σ _).symm)
  tensor a b := absorb_middle_end (((relabelGray k M σ).endMap i).map_id _) rfl
    (unrelab_comp σ a b (relabSpan_comp σ _ _).symm)

variable (k M) in
/-- Relabelling as a morphism over the endomorphisms of the unit. -/
def relabelHom : CentralCat.Hom
    (⟨gray k M, unitCentral k M⟩ : CentralCat.{0, 0} k (Fin 1) (UnitEnd k M))
    ⟨gray k M, unitCentral k M⟩ where
  functor := relabelGray k M σ
  compat :=
    { iso := relabelEndIso k M σ
      isMonoidal := isMonoidal_relabelEndIso σ
      halfBraiding := fun e {_ _} x => unrelab_pass σ e x _ _ }

variable (k M) in
/-- The loop at the unit with one step labelled `n`. -/
def labelledLoop (n : ℕ) : unitSpace k M ⟶ unitSpace k M where
  steps := 1
  paths := {([], [(n, [])])}
  length_eq := by simp
  src_mem := by simp [unitSpace]
  tgt_mem := by simp [tip, unitSpace]
  deg_eq := by simp [tip]

/-- Relabelling is the identity only for the identity map. -/
theorem relabelGray_ne_id {σ : ℕ ↪ ℕ} {n : ℕ} (hn : σ n ≠ n) :
    relabelGray k M σ ≠ 𝟙 (gray k M) := by
  intro e
  have e' := congrArg (fun Φ : gray k M ⟶ gray k M =>
    Span.paths ((Φ.endMap 0).obj (labelledLoop k M n) : unitSpace k M ⟶ _)) e
  change Finset.image (relab σ) {([], [(n, [])])} = {([], [(n, [])])} at e'
  simp [relab] at e'
  exact hn e'

/-- Relabelling by a map that is not surjective is no isomorphism: it misses a loop. -/
theorem not_isIso_relabelGray {σ : ℕ ↪ ℕ} {n : ℕ} (hn : n ∉ Set.range σ) :
    ¬ IsIso (relabelGray k M σ) := fun ⟨Ψ, _, h⟩ => by
  let paths (Φ : gray k M ⟶ gray k M) : Finset (Path M) :=
    Span.paths (k := k) (((Φ.fn 0 0).map ((gray k M).unit 0) ((gray k M).unit 0)).obj
      (labelledLoop k M n))
  have e : Finset.image (relab σ) (paths Ψ) = ({([], [(n, [])])} : Finset (Path M)) :=
    congrArg paths h
  obtain ⟨q, -, hq⟩ := Finset.mem_image.1 (e ▸ Finset.mem_singleton_self _ :
    (([], [(n, [])]) : Path M) ∈ Finset.image (relab σ) _)
  obtain ⟨q₁, _ | ⟨⟨m, v⟩, q₂⟩⟩ := q
  · simp [relab] at hq
  · simp [relab] at hq
    exact hn ⟨m, hq.2.1.1⟩

end ShortProofs.GradedPaths

end
