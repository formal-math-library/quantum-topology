import Canon.HigherFusion.FusionTwo.Classification.Centre
import Canon.Lemmas.ShortProofs.FusionTwo.GradedPaths.Gray

/-!
# Central endomorphisms of graded 2-vector spaces

Every endomorphism of the unit of graded 2-vector spaces passes every object, by moving its steps
from one side of a vertex to the other, and this is a central functor.  The braiding of the
endomorphisms of the unit exchanges steps, so is symmetric.  For the trivial monoid every central
endomorphism is of this form.

## Main definitions

* `ShortProofs.GradedPaths.unitCentral`: the central functor from the endomorphisms of the unit.

## Main results

* `ShortProofs.GradedPaths.braiding_comp_braiding`: the braiding is symmetric.
* `ShortProofs.GradedPaths.isEquivalence_lift`: an equivalence for the trivial monoid.
-/

open CategoryTheory Bicategory HigherFusion
open scoped Classical

noncomputable section

namespace ShortProofs.GradedPaths

variable {k M : Type} [Monoid M] [Field k]

section Cast

variable {a b a' b' : Space k M}

theorem paths_castEnd (h : a = b) (p : a ⟶ a) :
    ((LinearTwoCat.castEnd (B := twoCat k M) h).obj p : b ⟶ b).paths = p.paths := by
  subst h
  rfl

theorem mat_castEnd (h : a = b) {p q : a ⟶ a} (η : p ⟶ q) :
    mat ((LinearTwoCat.castEnd (B := twoCat k M) h).map η) = mat η := by
  subst h
  rfl

theorem mat_castSquare (ha : a = a') (hb : b = b') {p : a ⟶ a} {q : a ⟶ b} {r : b ⟶ b}
    (e : p ≫ q ≅ q ≫ r) {f : a' ⟶ b'} (hf : HEq q f) :
    mat (LinearTwoCat.castSquare (B := twoCat k M) ha hb e hf).hom = mat e.hom := by
  subst ha hb
  obtain rfl := eq_of_heq hf
  rfl

theorem mat_heq (ha : a = a') (hb : b = b') {f g : a ⟶ b} {f' g' : a' ⟶ b'} (hf : HEq f f')
    (hg : HEq g g') {η : f ⟶ g} {θ : f' ⟶ g'} (h : HEq η θ) : mat η = mat θ := by
  subst ha hb
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq h
  rfl

theorem sends_castSquare (ha : a = a') (hb : b = b') {p : a ⟶ a} {q : a ⟶ b} {r : b ⟶ b}
    (e : p ≫ q ≅ q ≫ r) {f : a' ⟶ b'} (hf : HEq q f) {u v : Path M} (h : Sends e.hom u v) :
    Sends (LinearTwoCat.castSquare (B := twoCat k M) ha hb e hf).hom u v := fun w => by
  rw [mat_castSquare]
  exact h w

end Cast

omit [Monoid M] [Field k] in
theorem pushR_nil (x : Path M) : pushR [] x = x := by simp [pushR, push]

omit [Monoid M] [Field k] in
theorem pushL_nil (x : Path M) : pushL [] x = x := by simp [pushL, push]

/-- An endomorphism of the unit object. -/
abbrev UnitEnd (k M : Type) [Monoid M] [Field k] : Type := (gray k M).EndUnit 0

variable {z z' : unitSpace k M ⟶ unitSpace k M} {x y : Space k M} {p : Vertex M} {q q' : Path M}

omit [Field k] in
theorem fst_eq_nil (hq : q ∈ z.paths) : q.1 = [] :=
  Finset.mem_singleton.1 (z.src_mem q hq)

omit [Field k] in
theorem tip_eq_nil (hq : q ∈ z.paths) : tip q.1 q.2 = [] :=
  Finset.mem_singleton.1 (z.tgt_mem q hq)

/-- An endomorphism of the unit beside `x`, on its right. -/
abbrev actR (x : Space k M) (z : unitSpace k M ⟶ unitSpace k M) : x ⟶ x :=
  (LinearTwoCat.castEnd (B := twoCat k M) (unit_tensor x)).obj ((rightSpread x).span z)

/-- An endomorphism of the unit beside `x`, on its left. -/
abbrev actL (x : Space k M) (z : unitSpace k M ⟶ unitSpace k M) : x ⟶ x :=
  (LinearTwoCat.castEnd (B := twoCat k M) (tensor_unit x)).obj ((leftSpread x).span z)

/-- The exchange of an endomorphism of the unit on the right with a 1-morphism. -/
abbrev swapR (z : unitSpace k M ⟶ unitSpace k M) {x y : Space k M} (f : x ⟶ y) :
    actR x z ≫ f ≅ f ≫ actR y z :=
  LinearTwoCat.castSquare (B := twoCat k M) (unit_tensor x) (unit_tensor y) (interchange z f)
    (LinearTwoCat.heq_obj (B := twoCat k M) (unit_tensor x) (unit_tensor y) (left_unit_heq x y) f)

/-- The exchange of an endomorphism of the unit on the left with a 1-morphism. -/
abbrev swapL (z : unitSpace k M ⟶ unitSpace k M) {x y : Space k M} (f : x ⟶ y) :
    actL x z ≫ f ≅ f ≫ actL y z :=
  LinearTwoCat.castSquare (B := twoCat k M) (tensor_unit x) (tensor_unit y)
    (interchange f z).symm
    (LinearTwoCat.heq_obj (B := twoCat k M) (tensor_unit x) (tensor_unit y) (right_unit_heq x y) f)

theorem paths_actR (x : Space k M) (z : unitSpace k M ⟶ unitSpace k M) :
    (actR x z).paths = ((rightSpread x).span z).paths :=
  paths_castEnd _ _

theorem paths_actL (x : Space k M) (z : unitSpace k M ⟶ unitSpace k M) :
    (actL x z).paths = ((leftSpread x).span z).paths :=
  paths_castEnd _ _

theorem mem_actR {w : Path M} :
    w ∈ (actR x z).paths ↔ ∃ p ∈ x.pts, ∃ q ∈ z.paths, pushR p q = w := by
  rw [paths_actR]
  exact (rightSpread x).mem_span

theorem mem_actL {w : Path M} :
    w ∈ (actL x z).paths ↔ ∃ p ∈ x.pts, ∃ q ∈ z.paths, pushL p q = w := by
  rw [paths_actL]
  exact (leftSpread x).mem_span

theorem injOn_pushR : Set.InjOn (fun i : Vertex M × Path M => pushR i.1 i.2)
    (↑(x.pts ×ˢ z.paths) : Set (Vertex M × Path M)) := fun _ hi _ hj e =>
  Prod.ext ((rightSpread x).push_inj (Finset.mem_product.1 hi).1 (Finset.mem_product.1 hj).1 e).1
    ((rightSpread x).push_inj (Finset.mem_product.1 hi).1 (Finset.mem_product.1 hj).1 e).2

theorem injOn_pushL : Set.InjOn (fun i : Vertex M × Path M => pushL i.1 i.2)
    (↑(x.pts ×ˢ z.paths) : Set (Vertex M × Path M)) := fun _ hi _ hj e =>
  Prod.ext ((leftSpread x).push_inj (Finset.mem_product.1 hi).1 (Finset.mem_product.1 hj).1 e).1
    ((leftSpread x).push_inj (Finset.mem_product.1 hi).1 (Finset.mem_product.1 hj).1 e).2

omit [Field k] in
theorem ends_eq {i : Vertex M × Path M} (hi : i ∈ x.pts ×ˢ z.paths) :
    (pushR i.1 i.2).1 = (pushL i.1 i.2).1 ∧
      tip (pushR i.1 i.2).1 (pushR i.1 i.2).2 = tip (pushL i.1 i.2).1 (pushL i.1 i.2).2 := by
  obtain ⟨-, hq⟩ := Finset.mem_product.1 hi
  rw [tip_push', tip_push', tip_eq_nil hq]
  exact ⟨by simp [push, fst_eq_nil hq], by simp⟩

/-- The passage of an endomorphism of the unit through a vertex. -/
def pass (z : unitSpace k M ⟶ unitSpace k M) (x : Space k M) : actR x z ≅ actL x z where
  hom := swapCell (x.pts ×ˢ z.paths) (fun i => pushR i.1 i.2) (fun i => pushL i.1 i.2)
    (fun i hi => mem_actR.2
      ⟨i.1, (Finset.mem_product.1 hi).1, i.2, (Finset.mem_product.1 hi).2, rfl⟩)
    (fun i hi => mem_actL.2
      ⟨i.1, (Finset.mem_product.1 hi).1, i.2, (Finset.mem_product.1 hi).2, rfl⟩)
    (fun _ hi => (ends_eq hi).1) fun _ hi => (ends_eq hi).2
  inv := swapCell (x.pts ×ˢ z.paths) (fun i => pushL i.1 i.2) (fun i => pushR i.1 i.2)
    (fun i hi => mem_actL.2
      ⟨i.1, (Finset.mem_product.1 hi).1, i.2, (Finset.mem_product.1 hi).2, rfl⟩)
    (fun i hi => mem_actR.2
      ⟨i.1, (Finset.mem_product.1 hi).1, i.2, (Finset.mem_product.1 hi).2, rfl⟩)
    (fun _ hi => (ends_eq hi).1.symm) fun _ hi => (ends_eq hi).2.symm
  hom_inv_id := eq_of_sends fun w hw => by
    obtain ⟨p, hp, q, hq, rfl⟩ := mem_actR.1 hw
    exact ⟨_, (sends_swapCell injOn_pushR (i := (p, q)) (Finset.mem_product.2 ⟨hp, hq⟩)).comp
      (sends_swapCell injOn_pushL (i := (p, q)) (Finset.mem_product.2 ⟨hp, hq⟩)),
      sends_eqToHom rfl hw⟩
  inv_hom_id := eq_of_sends fun w hw => by
    obtain ⟨p, hp, q, hq, rfl⟩ := mem_actL.1 hw
    exact ⟨_, (sends_swapCell injOn_pushL (i := (p, q)) (Finset.mem_product.2 ⟨hp, hq⟩)).comp
      (sends_swapCell injOn_pushR (i := (p, q)) (Finset.mem_product.2 ⟨hp, hq⟩)),
      sends_eqToHom rfl hw⟩

theorem sends_pass (hp : p ∈ x.pts) (hq : q ∈ z.paths) :
    Sends (pass z x).hom (pushR p q) (pushL p q) := by
  unfold pass
  dsimp only
  exact sends_swapCell injOn_pushR (i := (p, q)) (Finset.mem_product.2 ⟨hp, hq⟩)

theorem mat_comp_pass {e : x ⟶ x} (η : e ⟶ actR x z) (u : Path M) (hp : p ∈ x.pts)
    (hq : q ∈ z.paths) : mat (η ≫ (pass z x).hom) u (pushL p q) = mat η u (pushR p q) := by
  unfold pass
  dsimp only
  exact mat_comp_swapCell injOn_pushL (i := (p, q)) (Finset.mem_product.2 ⟨hp, hq⟩) η u

theorem sends_interchange_inv {a a' b b' : Space k M} (f : a ⟶ a') (g : b ⟶ b') {r : Path M}
    (hq : q ∈ f.paths) (hr : r ∈ g.paths) :
    Sends (interchange f g).inv (secondThen (q, r)) (firstThen (q, r)) := by
  unfold interchange
  dsimp only
  exact sends_swapCell (injOn_secondThen f g) (Finset.mem_product.2 ⟨hq, hr⟩)

/-- The passage is natural in the object. -/
theorem pass_natural (z : unitSpace k M ⟶ unitSpace k M) (f : x ⟶ y) :
    (pass z x).hom ▷ f ≫ (swapL z f).hom = (swapR z f).hom ≫ f ◁ (pass z y).hom :=
  eq_of_sends fun w hw => by
    obtain ⟨a, ha, r, hr, hm, rfl⟩ := exists_join hw
    obtain ⟨p, hp, q, hq, rfl⟩ := mem_actR.1 ha
    have hm' : p = r.1 := by simpa [tip_push', tip_eq_nil hq] using hm
    have t₁ : tip (pushL p q).1 (pushL p q).2 = r.1 := by
      rw [tip_push', tip_eq_nil hq, List.append_nil, hm']
    have t₂ : tip r.1 r.2 = (pushR (tip r.1 r.2) q).1 := by simp [push, fst_eq_nil hq]
    have e₁ : secondThen (r, q) = join (pushL p q) r := by
      simp [secondThen, tip_eq_nil hq, ← hm', pushR_nil]
    have e₂ : firstThen (r, q) = join r (pushL (tip r.1 r.2) q) := by
      simp [firstThen, fst_eq_nil hq, pushR_nil]
    have e₃ : firstThen (q, r) = join (pushR p q) r := by
      simp [firstThen, tip_eq_nil hq, ← hm', pushL_nil]
    have e₄ : secondThen (q, r) = join r (pushR (tip r.1 r.2) q) := by
      simp [secondThen, fst_eq_nil hq, pushL_nil]
    have h₁ := (sends_pass hp hq).wRight hr hm
    have h₂ : Sends (swapL z f).hom (join (pushL p q) r)
        (join r (pushL (tip r.1 r.2) q)) := by
      rw [← e₁, ← e₂]
      exact sends_castSquare _ _ _ _ (sends_interchange_inv f z hr hq)
    have h₃ : Sends (swapR z f).hom (join (pushR p q) r)
        (join r (pushR (tip r.1 r.2) q)) := by
      rw [← e₃, ← e₄]
      exact sends_castSquare _ _ _ _ (sends_interchange z f hq hr)
    exact ⟨_, h₁.comp h₂, h₃.comp ((sends_pass (f.tgt_mem r hr) hq).wLeft hr t₂)⟩

/-- The passage through a tensor product. -/
theorem pass_tensor (z : unitSpace k M ⟶ unitSpace k M) (x y : Space k M)
    (e₁ : actR (tensor x y) z = (rightSpread y).span (actR x z))
    (e₂ : (rightSpread y).span (actL x z) = (leftSpread x).span (actR y z))
    (e₃ : (leftSpread x).span (actL y z) = actL (tensor x y) z) :
    (pass z (tensor x y)).hom = eqToHom e₁ ≫ (rightSpread y).cell (pass z x).hom ≫ eqToHom e₂ ≫
      (leftSpread x).cell (pass z y).hom ≫ eqToHom e₃ :=
  eq_of_sends fun w hw => by
    obtain ⟨u, hu, q, hq, rfl⟩ := mem_actR.1 hw
    obtain ⟨s, hs, t, ht, rfl⟩ := mem_tensor.1 hu
    refine ⟨_, sends_pass hu hq, ?_⟩
    have h₁ := (sends_pass (x := x) hs hq).spread (rightSpread y) ht
    have h₂ := (sends_pass (x := y) ht hq).spread (leftSpread x) hs
    change Sends _ (pushR t (pushR s q)) (pushR t (pushL s q)) at h₁
    change Sends _ (pushL s (pushR t q)) (pushL s (pushL t q)) at h₂
    rw [pushR_pushR, ← pushL_pushR] at h₁
    rw [pushL_pushL] at h₂
    exact (sends_eqToHom _ hw).comp (h₁.comp ((sends_eqToHom _ h₁.mem.2.1).comp
      (h₂.comp (sends_eqToHom _ h₂.mem.2.1))))

/-- The passage is natural in the endomorphism. -/
theorem pass_natural_hom (a : z ⟶ z') (x : Space k M) :
    (LinearTwoCat.castEnd (B := twoCat k M) (unit_tensor x)).map ((rightSpread x).cell a) ≫
        (pass z' x).hom = (pass z x).hom ≫
      (LinearTwoCat.castEnd (B := twoCat k M) (tensor_unit x)).map ((leftSpread x).cell a) :=
  cell_ext_mem fun u hu v hv => by
    obtain ⟨p, hp, q, hq, rfl⟩ := mem_actR.1 hu
    obtain ⟨p', hp', r, hr, rfl⟩ := mem_actL.1 hv
    rw [mat_comp_of_sends (sends_pass hp hq)]
    refine (mat_comp_pass _ _ hp' hr).trans ?_
    change mat ((LinearTwoCat.castEnd (B := twoCat k M) _).map ((rightSpread x).cell a)) _ _ =
      mat ((LinearTwoCat.castEnd (B := twoCat k M) _).map ((leftSpread x).cell a)) _ _
    rw [mat_castEnd, mat_castEnd]
    exact ((rightSpread x).mat_cell a hp hp' hq hr).trans
      ((leftSpread x).mat_cell a hp hp' hq hr).symm

/-- The passage of a composite. -/
theorem pass_comp (z z' : unitSpace k M ⟶ unitSpace k M) (x : Space k M)
    (e₁ : actR x (z ≫ z') = actR x z ≫ actR x z') (e₂ : actL x z ≫ actL x z' = actL x (z ≫ z')) :
    (pass (z ≫ z') x).hom = eqToHom e₁ ≫ (pass z x).hom ▷ actR x z' ≫
      actL x z ◁ (pass z' x).hom ≫ eqToHom e₂ :=
  eq_of_sends fun w hw => by
    obtain ⟨p, hp, qq, hqq, rfl⟩ := mem_actR.1 hw
    refine ⟨_, sends_pass hp hqq, ?_⟩
    obtain ⟨q, hq, q', hq', -, rfl⟩ := exists_join hqq
    have t₁ : tip (pushR p q).1 (pushR p q).2 = (pushR p q').1 := by
      rw [tip_push', tip_eq_nil hq]
      simp [push, fst_eq_nil hq']
    have t₂ : tip (pushL p q).1 (pushL p q).2 = (pushR p q').1 := by
      rw [tip_push', tip_eq_nil hq]
      simp [push, fst_eq_nil hq']
    have h₁ := (sends_pass hp hq).wRight (mem_actR.2 ⟨p, hp, q', hq', rfl⟩) t₁
    have h₂ := (sends_pass hp hq').wLeft (mem_actL.2 ⟨p, hp, q, hq, rfl⟩) t₂
    rw [join_push] at h₁ h₂
    exact (sends_eqToHom _ hw).comp (h₁.comp (h₂.comp (sends_eqToHom _ h₂.mem.2.1)))

/-- Identities at both ends of an equation can be dropped. -/
theorem absorb_id {C : Type*} [Category C] {A A' B B' D : C} {mR : A ⟶ A} {mL : D ⟶ D}
    {F : A ⟶ D} {a : A ⟶ A'} {b : A' ⟶ B} {c : B ⟶ B'} {d : B' ⟶ D} (hR : mR = 𝟙 A)
    (hL : mL = 𝟙 D) (h : F = a ≫ b ≫ c ≫ d) : mR ≫ F = a ≫ b ≫ c ≫ d ≫ mL := by
  rw [hR, hL, Category.id_comp, Category.comp_id, h]

/-- An equation between identities at both ends. -/
theorem ends_id {C : Type*} [Category C] {A D : C} {mR : A ⟶ A} {mL : D ⟶ D} {F G : A ⟶ D}
    (hR : mR = 𝟙 A) (hL : mL = 𝟙 D) (h : F = G) : mR ≫ F = G ≫ mL := by
  rw [hR, hL, Category.id_comp, Category.comp_id, h]

open MonoidalCategory

variable (k M) in
/-- The endomorphisms of the unit as a central functor. -/
def unitCentral : (gray k M).CentralFunctor (UnitEnd k M) where
  fn _ := 𝟭 (UnitEnd k M)
  braided _ := (inferInstance : (𝟭 (UnitEnd k M)).Braided)
  linear _ := ⟨inferInstanceAs (𝟭 (UnitEnd k M)).Additive,
    inferInstanceAs ((𝟭 (UnitEnd k M)).Linear k)⟩
  halfBraiding e {_ _} x := pass e x
  natural e {_ _ _ _} f := pass_natural e f
  tensor e {_ _ _} x y := pass_tensor e x y _ _ _
  natural_hom {_ _} a {_ _} x := pass_natural_hom a x
  monoidal e e' {i j} x := by
    have h : ((gray k M).actRight (i := i) (j := j) x).map
        (Functor.LaxMonoidal.μ (𝟭 (UnitEnd k M)) e e') = 𝟙 _ :=
      CategoryTheory.Functor.map_id _ _
    have h' : ((gray k M).actLeft (i := i) (j := j) x).map
        (Functor.LaxMonoidal.μ (𝟭 (UnitEnd k M)) e e') = 𝟙 _ :=
      CategoryTheory.Functor.map_id _ _
    exact absorb_id h h' (pass_comp e e' x _ _)

/-- The interchange at the unit exchanges the steps of two loops. -/
theorem sends_braiding (a b : UnitEnd k M) {q q' : Path M}
    (hq : q ∈ (a : unitSpace k M ⟶ unitSpace k M).paths)
    (hq' : q' ∈ (b : unitSpace k M ⟶ unitSpace k M).paths) :
    Sends (X := unitSpace k M) (Y := unitSpace k M) (β_ a b).hom (join q q') (join q' q) := by
  intro w
  change mat (X := unitSpace k M) (Y := unitSpace k M)
    (((gray k M).grayMonoid 0).endUnitBraiding b a).inv _ _ = _
  have h := ((gray k M).grayMonoid 0).endUnitBraiding_inv b a
  rw [mat_heq (unit_tensor (unitSpace k M)).symm (unit_tensor (unitSpace k M)).symm ?_ ?_ h]
  rotate_left
  · exact LinearTwoCat.heq_comp (B := twoCat k M) (unit_tensor _).symm (unit_tensor _).symm
      (unit_tensor _).symm
      (heq_obj_left a) (heq_obj_right b)
  · exact LinearTwoCat.heq_comp (B := twoCat k M) (unit_tensor _).symm (unit_tensor _).symm
      (unit_tensor _).symm
      (heq_obj_right b) (heq_obj_left a)
  have e₁ : secondThen (q', q) = join q q' := by
    simp [secondThen, tip_eq_nil hq, fst_eq_nil hq', pushR_nil, pushL_nil]
  have e₂ : firstThen (q', q) = join q' q := by
    simp [firstThen, tip_eq_nil hq', fst_eq_nil hq, pushR_nil, pushL_nil]
  rw [← e₁, ← e₂]
  exact sends_interchange_inv b a hq' hq w
where
  heq_obj_left (a : UnitEnd k M) :
      HEq a (((gray k M).left ((gray k M).unit 0)).map _ _ |>.obj a) :=
    (LinearTwoCat.heq_obj ((gray k M).unit_tensor _) ((gray k M).unit_tensor _)
      ((gray k M).left_unit _ _) a).symm
  heq_obj_right (a : UnitEnd k M) :
      HEq a (((gray k M).right ((gray k M).unit 0)).map _ _ |>.obj a) :=
    (LinearTwoCat.heq_obj ((gray k M).tensor_unit _) ((gray k M).tensor_unit _)
      ((gray k M).right_unit _ _) a).symm

/-- The endomorphisms of the unit are symmetric. -/
theorem braiding_comp_braiding (a b : UnitEnd k M) : (β_ a b).hom ≫ (β_ b a).hom = 𝟙 (a ⊗ b) :=
  eq_of_sends (X := unitSpace k M) (Y := unitSpace k M) fun w hw => by
    obtain ⟨q, hq, q', hq', -, rfl⟩ := exists_join hw
    exact ⟨_, (sends_braiding a b hq hq').comp (sends_braiding b a hq' hq), sends_eqToHom rfl hw⟩

section Trivial

variable (w : (gray k M).CentralEnd)

/-- The half-braiding of a central endomorphism past `x`. -/
abbrev halfBraid (x : Space k M) : actR x (w.app 0) ≅ actL x (w.app 0) :=
  w.halfBraiding (i := 0) (j := 0) x

theorem mat_halfBraid_congr {x y : Space k M} (h : x = y) :
    mat (halfBraid w x).hom = mat (halfBraid w y).hom := by
  subst h
  rfl

omit [Field k] w in
theorem mem_unit_pts {x : Vertex M} : x ∈ (unitSpace k M).pts ↔ x = [] :=
  Finset.mem_singleton

omit w in
theorem mem_actR_unit {z : unitSpace k M ⟶ unitSpace k M} {u : Path M} :
    u ∈ (actR (unitSpace k M) z).paths ↔ u ∈ z.paths := by
  rw [paths_actR]
  exact mem_span_right_unit

omit w in
theorem mem_actL_unit {z : unitSpace k M ⟶ unitSpace k M} {u : Path M} :
    u ∈ (actL (unitSpace k M) z).paths ↔ u ∈ z.paths := by
  rw [paths_actL]
  exact mem_span_left_unit

omit w in
theorem sends_pass_unit {z : unitSpace k M ⟶ unitSpace k M} {q : Path M} (hq : q ∈ z.paths) :
    Sends (pass z (unitSpace k M)).hom q q := by
  have h := sends_pass (x := unitSpace k M) (mem_unit_pts.2 rfl) hq
  rwa [pushR_nil, pushL_nil] at h

/-- A half-braiding passes the unit by the identity. -/
theorem halfBraid_unit :
    (halfBraid w (unitSpace k M)).hom = (pass (w.app 0) (unitSpace k M)).hom := by
  set A := halfBraid w (unitSpace k M) with hA
  set P := pass (w.app 0) (unitSpace k M) with hP
  have key : mat A.hom = fun u v => ∑ q ∈ Span.paths (w.app 0 : unitSpace k M ⟶ _),
      mat A.hom u q * mat A.hom q v := by
    obtain ⟨e₁, e₂, e₃, h⟩ : ∃ e₁ e₂ e₃, (halfBraid w (tensor (unitSpace k M) (unitSpace k M))).hom =
        eqToHom e₁ ≫ (rightSpread (unitSpace k M)).cell A.hom ≫ eqToHom e₂ ≫
          (leftSpread (unitSpace k M)).cell A.hom ≫ eqToHom e₃ :=
      ⟨_, _, _, w.tensor (i := 0) (j := 0) (l := 0) (unitSpace k M) (unitSpace k M)⟩
    funext u v
    conv_lhs => rw [hA, ← mat_halfBraid_congr w (unit_tensor (unitSpace k M)), h]
    rw [mat_eqToHom_comp, mat_comp]
    refine Finset.sum_congr (Finset.ext fun q => mem_span_right_unit.trans mem_actL_unit)
      fun q _ => ?_
    rw [mat_cell_right_unit, mat_eqToHom_comp, mat_comp_eqToHom, mat_cell_left_unit]
  have hmat : ∀ (u v : Path M), v ∈ Span.paths (w.app 0 : unitSpace k M ⟶ _) →
      mat (A.hom ≫ P.inv) u v = mat A.hom u v := fun u v hv => by
    have hm := congrFun (congrFun (congrArg mat
      ((Category.assoc A.hom P.inv P.hom).trans ((congrArg (A.hom ≫ ·) P.inv_hom_id).trans
        (Category.comp_id _)))) u) v
    rw [← hm]
    have h := mat_comp_pass (A.hom ≫ P.inv) u (mem_unit_pts.2 rfl) hv
    rw [pushR_nil, pushL_nil] at h
    exact h.symm
  have hidem : (A.hom ≫ P.inv) ≫ A.hom ≫ P.inv = A.hom ≫ P.inv := by
    refine cell_ext_mem fun u _ v hv => ?_
    have hv' := mem_actR_unit.1 hv
    rw [mat_comp, hmat u v hv', key]
    refine Finset.sum_congr (Finset.ext fun q => mem_actR_unit) fun q hq => ?_
    rw [hmat u q hq, hmat q v hv']
  have h1 : A.hom ≫ P.inv = 𝟙 _ :=
    (cancel_epi (A.hom ≫ P.inv)).1 (hidem.trans (Category.comp_id _).symm)
  calc A.hom = (A.hom ≫ P.inv) ≫ P.hom := by simp
    _ = P.hom := by rw [h1, Category.id_comp]

/-- A vertex as a path from the unit. -/
def point {x : Space k M} {p : Vertex M} (hp : p ∈ x.pts) [Subsingleton M] :
    unitSpace k M ⟶ x where
  steps := 1
  paths := {([], [(0, p)])}
  length_eq := by simp
  src_mem := by simp [unitSpace]
  tgt_mem := by simp [tip, hp]
  deg_eq := by simp [eq_iff_true_of_subsingleton]

/-- For the trivial monoid a central endomorphism passes every object by moving steps. -/
theorem halfBraid_eq [Subsingleton M] (x : Space k M) :
    (halfBraid w x).hom = (pass (w.app 0) x).hom := by
  have nat : ∀ {p : Vertex M} (hp : p ∈ x.pts),
      point hp ◁ (halfBraid w x).hom = point hp ◁ (pass (w.app 0) x).hom := fun {p} hp => by
    have h : (halfBraid w (unitSpace k M)).hom ▷ point hp ≫ (swapL (w.app 0) (point hp)).hom =
        (swapR (w.app 0) (point hp)).hom ≫ point hp ◁ (halfBraid w x).hom :=
      w.natural (i := 0) (j := 0) (point hp)
    rw [halfBraid_unit] at h
    exact (cancel_epi _).1 (h.symm.trans (pass_natural (w.app 0) (point hp)))
  refine cell_ext_mem fun u hu v _ => ?_
  obtain ⟨p, hp, q, hq, rfl⟩ := mem_actR.1 hu
  have hc : (([], [(0, p)]) : Path M) ∈ (point hp).paths := Finset.mem_singleton_self _
  by_cases hv : v.1 = p
  · have hu1 : (pushR p q).1 = p := by simp [push, fst_eq_nil hq]
    have hl := (point hp).length_eq _ hc
    have h := congrFun (congrFun (congrArg mat (nat hp)) (join ([], [(0, p)]) (pushR p q)))
      (join ([], [(0, p)]) v)
    change mat (wLeft (point hp) _) _ _ = mat (wLeft (point hp) _) _ _ at h
    rw [mat_wLeft_pos _ _ (by rw [head_join hl, head_join hl]) (by rwa [head_join hl]),
      mat_wLeft_pos _ _ (by rw [head_join hl, head_join hl]) (by rwa [head_join hl]),
      rest_join hl (by simp [tip, hu1]), rest_join hl (by simp [tip, hv])] at h
    exact h
  · have off : ∀ η : actR x (w.app 0) ⟶ actL x (w.app 0), mat η (pushR p q) v = 0 := fun η => by
      by_contra hne
      exact hv ((mat_supp η hne).2.2.1.symm.trans (by simp [push, fst_eq_nil hq]))
    rw [off, off]

/-- For the trivial monoid the central functor is an equivalence. -/
theorem isEquivalence_lift [Subsingleton M] : (unitCentral k M).lift.IsEquivalence where
  faithful := ⟨fun h => congrArg (fun f => LinearGrayCat.CentralEnd.Hom.app f 0) h⟩
  full := ⟨fun f => ⟨f.app 0, LinearGrayCat.CentralEnd.Hom.ext (funext fun i => by
    obtain rfl := Fin.fin_one_eq_zero i
    rfl)⟩⟩
  essSurj := ⟨fun w => by
    have e : ∀ i, w.app 0 = w.app i := fun i => by rw [Fin.fin_one_eq_zero i]
    refine ⟨w.app 0, ⟨
      { hom := ⟨fun i => eqToHom (e i), fun {i j} x => ?_⟩
        inv := ⟨fun i => eqToHom (e i).symm, fun {i j} x => ?_⟩
        hom_inv_id := ?_
        inv_hom_id := ?_ }⟩⟩
    · obtain rfl := Fin.fin_one_eq_zero i
      obtain rfl := Fin.fin_one_eq_zero j
      exact ends_id (CategoryTheory.Functor.map_id _ _) (CategoryTheory.Functor.map_id _ _)
        (halfBraid_eq w x)
    · obtain rfl := Fin.fin_one_eq_zero i
      obtain rfl := Fin.fin_one_eq_zero j
      exact ends_id (CategoryTheory.Functor.map_id _ _) (CategoryTheory.Functor.map_id _ _)
        (halfBraid_eq w x).symm
    · exact LinearGrayCat.CentralEnd.Hom.ext (funext fun i => eqToHom_trans (e i) (e i).symm)
    · exact LinearGrayCat.CentralEnd.Hom.ext (funext fun i => eqToHom_trans (e i).symm (e i))⟩

end Trivial

end ShortProofs.GradedPaths
