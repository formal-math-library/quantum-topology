import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.ComposedBoxes
import Canon.Other.Proofs.LinkHomology.Spectrum.DiagramRefinement
import Mathlib.Data.Fintype.Card
import Mathlib.Topology.LocallyFinite

/-!
# Existence of spatial refinements of diagrams in the Burnside category

Families of boxes are chosen by induction on the length of chains. The families already chosen
agree on the intersections of the faces of the next cube of times, so they glue to a family on
its boundary, which extends because the space of boxes is highly connected.
-/

universe v u

namespace Canon

namespace LinkHomology

open CategoryTheory
open scoped unitInterval
open Set

variable {C : Type u} [Category.{v} C] {F : BurnsideFunctor C} {k : ℕ}

namespace BurnsideFunctor

variable (F) {x y z : C} {f : x ⟶ y} {g : y ⟶ z} {h : x ⟶ z}

/-- The labelled boxes of a composite: those of the second family inside those of the first. -/
noncomputable def compBoxes (he : f ≫ g = h)
    (e : BoxSpace k (F.src : F.hom f → F.obj x)) (e' : BoxSpace k (F.src : F.hom g → F.obj y)) :
    BoxSpace k (F.src : F.hom h → F.obj x) :=
  ⟨fun z => (e.box ((F.comp he).symm z).1.2).comp (e'.box ((F.comp he).symm z).1.1),
    fun _ => (Box.comp_toSet_subset (e'.subset_unit _)).trans (e.subset_unit _),
    fun z z' hne hz => by
    obtain ⟨⟨⟨b, a⟩, hba⟩, rfl⟩ := (F.comp he).surjective z
    obtain ⟨⟨⟨b', a'⟩, hba'⟩, rfl⟩ := (F.comp he).surjective z'
    simp only [Equiv.symm_apply_apply]
    rw [F.src_comp, F.src_comp] at hz
    rcases eq_or_ne a a' with rfl | ha
    · refine Box.comp_disjoint (e'.disjoint b b' (fun hb => hne ?_) (hba.trans hba'.symm))
      subst hb; rfl
    · exact (e.disjoint a a' ha hz).mono (Box.comp_toSet_subset (e'.subset_unit _))
        (Box.comp_toSet_subset (e'.subset_unit _))⟩

/-- The composite family puts the box of a composite label inside the box of its first part. -/
theorem compBoxes_box_comp (he : f ≫ g = h)
    (e : BoxSpace k (F.src : F.hom f → F.obj x))
    (e' : BoxSpace k (F.src : F.hom g → F.obj y)) (q) :
    (F.compBoxes he e e').box (F.comp he q) = (e.box q.1.2).comp (e'.box q.1.1) := by
  simp [compBoxes, BoxSpace.box]

/-- Composition of families of boxes is continuous. -/
theorem continuous_compBoxes (he : f ≫ g = h) {T : Type*}
    [TopologicalSpace T] {e : T → BoxSpace k (F.src : F.hom f → F.obj x)}
    {e' : T → BoxSpace k (F.src : F.hom g → F.obj y)} (hf : Continuous e)
    (hg : Continuous e') : Continuous fun t => F.compBoxes he (e t) (e' t) :=
  BoxSpace.isInducing_box.continuous_iff.2 <| continuous_pi fun _ =>
    Box.continuous_comp.comp
      (((BoxSpace.continuous_box _).comp hf).prodMk ((BoxSpace.continuous_box _).comp hg))

/-- Composition of families of boxes is associative. -/
theorem compBoxes_assoc {w : C} {l : z ⟶ w} {gl : y ⟶ w} {fgl : x ⟶ w} (e₁ : f ≫ g = h)
    (e₂ : g ≫ l = gl) (e₃ : f ≫ gl = fgl) (e₄ : h ≫ l = fgl)
    (p : BoxSpace k (F.src : F.hom f → F.obj x)) (q : BoxSpace k (F.src : F.hom g → F.obj y))
    (r : BoxSpace k (F.src : F.hom l → F.obj z)) :
    F.compBoxes e₃ p (F.compBoxes e₂ q r) = F.compBoxes e₄ (F.compBoxes e₁ p q) r := by
  refine BoxSpace.ext (funext fun s => ?_)
  obtain ⟨⟨⟨d, a⟩, hda⟩, rfl⟩ := (F.comp e₃).surjective s
  obtain ⟨⟨⟨c, b⟩, hcb⟩, rfl⟩ := (F.comp e₂).surjective d
  have hba : F.src b = F.tgt a := (F.src_comp e₂ ⟨(c, b), hcb⟩).symm.trans hda
  rw [F.compBoxes_box_comp, F.compBoxes_box_comp, F.comp_assoc e₁ e₂ e₃ e₄ a b c hba hcb,
    F.compBoxes_box_comp, F.compBoxes_box_comp, Box.comp_assoc']

end BurnsideFunctor

namespace MorphismChain

variable {u w : C} {f : u ⟶ w} {m : ℕ} (c : MorphismChain f m)

/-- The chain between two intermediate objects, through the objects selected by `φ`. -/
def restrictBetween {i j : Fin m} (hij : i < j) {m' : ℕ} (φ : Fin m' → Fin m) (hφ : StrictMono φ)
    (hi : ∀ q, i < φ q) (hj : ∀ q, φ q < j) : MorphismChain (c.between hij) m' where
  obj := c.obj ∘ φ
  above q := c.between (hi q)
  below q := c.between (hj q)
  between h := c.between (hφ h)
  above_below _ := c.between_between _ _
  above_between _ := c.between_between _ _
  between_below _ := c.between_between _ _
  between_between _ _ := c.between_between _ _
  not_isIdentity := c.not_isIdentity_between hij
  not_isIdentity_above _ := c.not_isIdentity_between _
  not_isIdentity_below _ := c.not_isIdentity_between _
  not_isIdentity_between _ := c.not_isIdentity_between _

end MorphismChain

/-- A family of boxes for every chain of morphisms, with no coherence imposed. -/
def ChainFamily (F : BurnsideFunctor C) (k : ℕ) : Type max u v :=
  ∀ (u w : C) (f : u ⟶ w) (m : ℕ), MorphismChain f m →
    C(Fin m → I, BoxSpace k (F.src : F.hom f → F.obj u))

/-- Coherence of a family on chains with fewer than `M` intermediate objects. -/
def ChainFamily.IsCoherentBelow (b : ChainFamily F k) (M : ℕ) : Prop :=
  (∀ (u w : C) (f : u ⟶ w) (m : ℕ) (c : MorphismChain f (m + 1))
    (i : Fin (m + 1)) (t : Fin (m + 1) → I), m + 1 < M → t i = 1 →
      b u w f _ c t = b u w f _ (c.removeNth i) (t ∘ i.succAbove)) ∧
  ∀ (u w : C) (f : u ⟶ w) (m : ℕ) (c : MorphismChain f m)
    (i : Fin m) (t : Fin m → I), m < M → t i = 0 →
      b u w f _ c t = F.compBoxes (c.above_below i)
        (b u (c.obj i) _ _ (c.before i) (t ∘ Fin.castLE i.isLt.le))
        (b (c.obj i) w _ _ (c.after i) fun j => t ⟨i + 1 + j, by omega⟩)

namespace ChainFamily

section
variable (b : ChainFamily F k) {u w : C} {f : u ⟶ w} {N : ℕ} (c₀ : MorphismChain f N)

/-- The family of a subchain at the times selected with it. -/
noncomputable def onSub {m : ℕ} (φ : Fin m → Fin N) (hφ : StrictMono φ) (t : Fin N → I) :
    BoxSpace k (F.src : F.hom f → F.obj u) :=
  b u w f m (c₀.restrict φ hφ) (t ∘ φ)

/-- The family of the chain before an intermediate object, at the times selected with it. -/
noncomputable def onBefore (i : Fin N) {m : ℕ} (φ : Fin m → Fin N) (hφ : StrictMono φ)
    (hi : ∀ q, φ q < i) (t : Fin N → I) :
    BoxSpace k (F.src : F.hom (c₀.above i) → F.obj u) :=
  b u (c₀.obj i) _ m (c₀.restrictBefore i φ hφ hi) (t ∘ φ)

/-- The family of the chain after an intermediate object, at the times selected with it. -/
noncomputable def onAfter (i : Fin N) {m : ℕ} (φ : Fin m → Fin N) (hφ : StrictMono φ)
    (hi : ∀ q, i < φ q) (t : Fin N → I) :
    BoxSpace k (F.src : F.hom (c₀.below i) → F.obj (c₀.obj i)) :=
  b (c₀.obj i) w _ m (c₀.restrictAfter i φ hφ hi) (t ∘ φ)

/-- The family of the chain between two intermediate objects, at the times selected with it. -/
noncomputable def onBetween {i j : Fin N} (hij : i < j) {m : ℕ} (φ : Fin m → Fin N)
    (hφ : StrictMono φ) (hi : ∀ q, i < φ q) (hj : ∀ q, φ q < j) (t : Fin N → I) :
    BoxSpace k (F.src : F.hom (c₀.between hij) → F.obj (c₀.obj i)) :=
  b (c₀.obj i) (c₀.obj j) _ m (c₀.restrictBetween hij φ hφ hi hj) (t ∘ φ)

theorem onSub_congr {m m' : ℕ} (e : m' = m) {φ : Fin m → Fin N} {φ' : Fin m' → Fin N}
    (h : ∀ q, (φ' q : ℕ) = φ (Fin.cast e q)) (hφ : StrictMono φ) (hφ' : StrictMono φ')
    (t : Fin N → I) : onSub b c₀ φ' hφ' t = onSub b c₀ φ hφ t := by
  subst e
  obtain rfl : φ' = φ := funext fun q => Fin.ext (h q)
  rfl

theorem onBefore_congr {i : Fin N} {m m' : ℕ} (e : m' = m) {φ : Fin m → Fin N}
    {φ' : Fin m' → Fin N} (h : ∀ q, (φ' q : ℕ) = φ (Fin.cast e q)) (hφ : StrictMono φ)
    (hφ' : StrictMono φ') (hi : ∀ q, φ q < i) (hi' : ∀ q, φ' q < i) (t : Fin N → I) :
    onBefore b c₀ i φ' hφ' hi' t = onBefore b c₀ i φ hφ hi t := by
  subst e
  obtain rfl : φ' = φ := funext fun q => Fin.ext (h q)
  rfl

theorem onAfter_congr {i : Fin N} {m m' : ℕ} (e : m' = m) {φ : Fin m → Fin N}
    {φ' : Fin m' → Fin N} (h : ∀ q, (φ' q : ℕ) = φ (Fin.cast e q)) (hφ : StrictMono φ)
    (hφ' : StrictMono φ') (hi : ∀ q, i < φ q) (hi' : ∀ q, i < φ' q) (t : Fin N → I) :
    onAfter b c₀ i φ' hφ' hi' t = onAfter b c₀ i φ hφ hi t := by
  subst e
  obtain rfl : φ' = φ := funext fun q => Fin.ext (h q)
  rfl

section
variable {b} {M : ℕ} (hb : b.IsCoherentBelow M)
include hb

/-- At a time `0` the family of a subchain splits at that object. -/
theorem onSub_eq_zero {m : ℕ} (hm : m < M) {φ : Fin m → Fin N} (hφ : StrictMono φ)
    {t : Fin N → I} (p : Fin m) {z : Fin N} (hz : φ p = z) (ht : t z = 0)
    {mb ma : ℕ} (hmb : mb = p) (hma : ma = m - (p + 1))
    {φb : Fin mb → Fin N} (hφb : StrictMono φb) (hb' : ∀ q, φb q < z)
    {φa : Fin ma → Fin N} (hφa : StrictMono φa) (ha' : ∀ q, z < φa q)
    (eb : ∀ q : Fin mb, (φb q : ℕ) = φ ⟨q, by omega⟩)
    (ea : ∀ q : Fin ma, (φa q : ℕ) = φ ⟨p + 1 + q, by omega⟩) :
    onSub b c₀ φ hφ t = F.compBoxes (c₀.above_below z)
      (onBefore b c₀ z φb hφb hb' t) (onAfter b c₀ z φa hφa ha' t) := by
  subst hz hmb hma
  obtain rfl : φb = fun q : Fin (p : ℕ) => φ ⟨q, by omega⟩ := funext fun q => Fin.ext (eb q)
  obtain rfl : φa = fun q : Fin (m - (p + 1)) => φ ⟨p + 1 + q, by omega⟩ :=
    funext fun q => Fin.ext (ea q)
  exact hb.2 u w f m (c₀.restrict φ hφ) p (t ∘ φ) hm ht

/-- At a time `0` the family of a chain before an object splits there. -/
theorem onBefore_eq_zero {m : ℕ} (hm : m < M) {φ : Fin m → Fin N} (hφ : StrictMono φ)
    {j : Fin N} (hj : ∀ q, φ q < j) {t : Fin N → I} (p : Fin m) {z : Fin N} (hz : φ p = z)
    (hzj : z < j) (ht : t z = 0) {mb ma : ℕ} (hmb : mb = p) (hma : ma = m - (p + 1))
    {φb : Fin mb → Fin N} (hφb : StrictMono φb) (hb' : ∀ q, φb q < z)
    {φa : Fin ma → Fin N} (hφa : StrictMono φa) (ha' : ∀ q, z < φa q) (ha'' : ∀ q, φa q < j)
    (eb : ∀ q : Fin mb, (φb q : ℕ) = φ ⟨q, by omega⟩)
    (ea : ∀ q : Fin ma, (φa q : ℕ) = φ ⟨p + 1 + q, by omega⟩) :
    onBefore b c₀ j φ hφ hj t = F.compBoxes (c₀.above_between hzj)
      (onBefore b c₀ z φb hφb hb' t) (onBetween b c₀ hzj φa hφa ha' ha'' t) := by
  subst hz hmb hma
  obtain rfl : φb = fun q : Fin (p : ℕ) => φ ⟨q, by omega⟩ := funext fun q => Fin.ext (eb q)
  obtain rfl : φa = fun q : Fin (m - (p + 1)) => φ ⟨p + 1 + q, by omega⟩ :=
    funext fun q => Fin.ext (ea q)
  exact hb.2 u (c₀.obj j) _ m (c₀.restrictBefore j φ hφ hj) p (t ∘ φ) hm ht

/-- At a time `0` the family of a chain after an object splits there. -/
theorem onAfter_eq_zero {m : ℕ} (hm : m < M) {φ : Fin m → Fin N} (hφ : StrictMono φ)
    {i : Fin N} (hi : ∀ q, i < φ q) {t : Fin N → I} (p : Fin m) {z : Fin N} (hz : φ p = z)
    (hiz : i < z) (ht : t z = 0) {mb ma : ℕ} (hmb : mb = p) (hma : ma = m - (p + 1))
    {φb : Fin mb → Fin N} (hφb : StrictMono φb) (hb' : ∀ q, φb q < z) (hb'' : ∀ q, i < φb q)
    {φa : Fin ma → Fin N} (hφa : StrictMono φa) (ha' : ∀ q, z < φa q)
    (eb : ∀ q : Fin mb, (φb q : ℕ) = φ ⟨q, by omega⟩)
    (ea : ∀ q : Fin ma, (φa q : ℕ) = φ ⟨p + 1 + q, by omega⟩) :
    onAfter b c₀ i φ hφ hi t = F.compBoxes (c₀.between_below hiz)
      (onBetween b c₀ hiz φb hφb hb'' hb' t) (onAfter b c₀ z φa hφa ha' t) := by
  subst hz hmb hma
  obtain rfl : φb = fun q : Fin (p : ℕ) => φ ⟨q, by omega⟩ := funext fun q => Fin.ext (eb q)
  obtain rfl : φa = fun q : Fin (m - (p + 1)) => φ ⟨p + 1 + q, by omega⟩ :=
    funext fun q => Fin.ext (ea q)
  exact hb.2 (c₀.obj i) w _ m (c₀.restrictAfter i φ hφ hi) p (t ∘ φ) hm ht

/-- At a time `1` the family of a subchain forgets that object. -/
theorem onSub_eq_one {m : ℕ} (hm : m + 1 < M) {φ : Fin (m + 1) → Fin N} (hφ : StrictMono φ)
    {t : Fin N → I} (p : Fin (m + 1)) (ht : t (φ p) = 1)
    {φ' : Fin m → Fin N} (hφ' : StrictMono φ') (e : ∀ q, φ' q = φ (p.succAbove q)) :
    onSub b c₀ φ hφ t = onSub b c₀ φ' hφ' t := by
  obtain rfl : φ' = φ ∘ p.succAbove := funext e
  exact hb.1 u w f m (c₀.restrict φ hφ) p (t ∘ φ) hm ht

/-- At a time `1` the family of a chain before an object forgets that time's object. -/
theorem onBefore_eq_one {m : ℕ} (hm : m + 1 < M) {φ : Fin (m + 1) → Fin N} (hφ : StrictMono φ)
    {j : Fin N} (hj : ∀ q, φ q < j) {t : Fin N → I} (p : Fin (m + 1)) (ht : t (φ p) = 1)
    {φ' : Fin m → Fin N} (hφ' : StrictMono φ') (hj' : ∀ q, φ' q < j)
    (e : ∀ q, φ' q = φ (p.succAbove q)) :
    onBefore b c₀ j φ hφ hj t = onBefore b c₀ j φ' hφ' hj' t := by
  obtain rfl : φ' = φ ∘ p.succAbove := funext e
  exact hb.1 u (c₀.obj j) _ m (c₀.restrictBefore j φ hφ hj) p (t ∘ φ) hm ht

/-- At a time `1` the family of a chain after an object forgets that time's object. -/
theorem onAfter_eq_one {m : ℕ} (hm : m + 1 < M) {φ : Fin (m + 1) → Fin N} (hφ : StrictMono φ)
    {i : Fin N} (hi : ∀ q, i < φ q) {t : Fin N → I} (p : Fin (m + 1)) (ht : t (φ p) = 1)
    {φ' : Fin m → Fin N} (hφ' : StrictMono φ') (hi' : ∀ q, i < φ' q)
    (e : ∀ q, φ' q = φ (p.succAbove q)) :
    onAfter b c₀ i φ hφ hi t = onAfter b c₀ i φ' hφ' hi' t := by
  obtain rfl : φ' = φ ∘ p.succAbove := funext e
  exact hb.1 (c₀.obj i) w _ m (c₀.restrictAfter i φ hφ hi) p (t ∘ φ) hm ht

end
end

section
variable (b : ChainFamily F k) {u w : C} {f : u ⟶ w} {M : ℕ} (c : MorphismChain f M)

/-- Every index but `i`, in increasing order. -/
def skip (i : Fin M) (q : Fin (M - 1)) : Fin M :=
  ⟨if (q : ℕ) < i then q else q + 1, by split <;> omega⟩

theorem strictMono_skip (i : Fin M) : StrictMono (skip i) := fun p q h => by
  simp only [skip, Fin.lt_def] at h ⊢
  split <;> split <;> omega

/-- The indices below `i`, in increasing order. -/
def below' (i : Fin M) (q : Fin (i : ℕ)) : Fin M := ⟨q, by omega⟩

theorem strictMono_below' (i : Fin M) : StrictMono (below' i) := fun _ _ h => h

theorem below'_lt (i : Fin M) (q : Fin (i : ℕ)) : below' i q < i := q.isLt

/-- The indices above `i`, in increasing order. -/
def above' (i : Fin M) (q : Fin (M - (i + 1))) : Fin M := ⟨i + 1 + q, by omega⟩

theorem strictMono_above' (i : Fin M) : StrictMono (above' i) := fun p q h => by
  simp only [above', Fin.lt_def] at h ⊢
  omega

theorem lt_above' (i : Fin M) (q : Fin (M - (i + 1))) : i < above' i q := by
  simp only [above', Fin.lt_def]
  omega

/-- The family of boxes prescribed on a face of the cube of times of a chain: the face where
coordinate `i` is `1` if `e` holds, and `0` otherwise. -/
noncomputable def face (i : Fin M) :
    Bool → (Fin M → I) → BoxSpace k (F.src : F.hom f → F.obj u)
  | false, t => F.compBoxes (c.above_below i)
      (onBefore b c i (below' i) (strictMono_below' i) (below'_lt i) t)
      (onAfter b c i (above' i) (strictMono_above' i) (lt_above' i) t)
  | true, t => onSub b c (skip i) (strictMono_skip i) t

theorem continuous_face (i : Fin M) : ∀ e, Continuous (face b c i e)
  | false => F.continuous_compBoxes (c.above_below i)
      ((b u (c.obj i) _ _ _).continuous.comp (continuous_pi fun _ => continuous_apply _))
      ((b (c.obj i) w _ _ _).continuous.comp (continuous_pi fun _ => continuous_apply _))
  | true => (b u w f _ _).continuous.comp (continuous_pi fun _ => continuous_apply _)

variable {b}

/-- The prescriptions on two faces agree where they meet. -/
theorem face_eq_aux (hb : b.IsCoherentBelow M) {t : Fin M → I} {i j : Fin M} (hij : i < j)
    {e e' : Bool} (hi : t i = if e then 1 else 0) (hj : t j = if e' then 1 else 0) :
    face b c i e t = face b c j e' t := by
  have hij' : (i : ℕ) < j := hij
  have hjM := j.isLt
  cases e <;> cases e' <;>
    simp only [Bool.false_eq_true, if_false, if_true] at hi hj <;> simp only [face]
  · let φm : Fin ((j : ℕ) - (i + 1)) → Fin M := fun q => ⟨i + 1 + q, by omega⟩
    have hφm : StrictMono φm := fun p q h => by simp only [φm, Fin.lt_def] at h ⊢; omega
    have h1 : ∀ q, i < φm q := fun q => by simp only [φm, Fin.lt_def]; omega
    have h2 : ∀ q, φm q < j := fun q => by simp only [φm, Fin.lt_def]; omega
    rw [onAfter_eq_zero c hb (by omega) (strictMono_above' i) (lt_above' i)
        ⟨j - (i + 1), by omega⟩ (z := j) (Fin.ext (by simp only [above']; omega)) hij hj rfl
        (by simp only; omega) hφm h2 h1 (strictMono_above' j) (lt_above' j) (fun q => rfl)
        (fun q => by simp only [above']; omega),
      onBefore_eq_zero c hb j.isLt (strictMono_below' j) (below'_lt j) ⟨i, hij'⟩ (z := i) rfl hij
        hi rfl rfl (strictMono_below' i) (below'_lt i) hφm h1 h2 (fun q => rfl) fun q => rfl]
    exact F.compBoxes_assoc _ _ _ _ _ _ _
  · obtain ⟨a, ha⟩ : ∃ a, M - (i + 1) = a + 1 := ⟨M - (i + 1) - 1, by omega⟩
    let φ : Fin (a + 1) → Fin M := fun q => ⟨i + 1 + q, by omega⟩
    have hφ : StrictMono φ := fun p q h => by simp only [φ, Fin.lt_def] at h ⊢; omega
    have hiφ : ∀ q, i < φ q := fun q => by simp only [φ, Fin.lt_def]; omega
    let p : Fin (a + 1) := ⟨j - (i + 1), by omega⟩
    have hp : φ p = j := Fin.ext (by simp only [φ, p]; omega)
    rw [onAfter_congr b c (m := a + 1) (φ := φ) (φ' := above' i) ha (fun q => rfl) hφ
        (strictMono_above' i) hiφ,
      onAfter_eq_one c hb (φ' := φ ∘ p.succAbove) (by omega) hφ hiφ p (hp.symm ▸ hj)
        (hφ.comp (Fin.strictMono_succAbove p)) (fun q => hiφ _) fun q => rfl]
    refine (onSub_eq_zero c hb (by omega) (strictMono_skip j) ⟨i, by omega⟩ (z := i)
      (Fin.ext (by simp only [skip]; split <;> omega)) hi rfl (by simp only; omega)
      (strictMono_below' i) (below'_lt i) (hφ.comp (Fin.strictMono_succAbove p)) (fun q => hiφ _)
      (fun q => by have : (q : ℕ) < i := q.isLt; simp only [below', skip]; split <;> omega)
      fun q => ?_).symm
    simp only [φ, p, skip, Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
    split_ifs <;> simp at * <;> omega
  · obtain ⟨a, ha⟩ : ∃ a, (j : ℕ) = a + 1 := ⟨j - 1, by omega⟩
    let φ : Fin (a + 1) → Fin M := fun q => ⟨q, by omega⟩
    have hφ : StrictMono φ := fun _ _ h => h
    have hφj : ∀ q, φ q < j := fun q => by simp only [φ, Fin.lt_def]; omega
    let p : Fin (a + 1) := ⟨i, by omega⟩
    rw [onBefore_congr b c (m := a + 1) (φ := φ) (φ' := below' j) ha (fun q => rfl) hφ
        (strictMono_below' j) hφj,
      onBefore_eq_one c hb (φ' := φ ∘ p.succAbove) (by omega) hφ hφj p hi
        (hφ.comp (Fin.strictMono_succAbove p)) (fun q => hφj _) fun q => rfl]
    refine onSub_eq_zero c hb (by omega) (strictMono_skip i) ⟨j - 1, by omega⟩ (z := j)
      (Fin.ext (by simp only [skip]; split <;> omega)) hj (by simp only; omega)
      (by simp only; omega) (hφ.comp (Fin.strictMono_succAbove p)) (fun q => hφj _)
      (strictMono_above' j) (lt_above' j) (fun q => ?_)
      fun q => by simp only [above', skip]; split <;> omega
    simp only [φ, p, skip, Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
    split_ifs <;> simp at *
  · obtain ⟨a, rfl⟩ : ∃ a, M = a + 2 := ⟨M - 2, by omega⟩
    let φ' : Fin a → Fin (a + 2) := fun q =>
      skip i (⟨if (q : ℕ) + 1 < j then q else q + 1, by split <;> omega⟩ : Fin (a + 1))
    have hφ' : StrictMono φ' := fun p q h => by
      simp only [φ', skip, Fin.lt_def] at h ⊢
      split_ifs <;> omega
    rw [onSub_eq_one c hb (φ' := φ') (by omega) (φ := skip i) (strictMono_skip i)
        (⟨j - 1, by omega⟩ : Fin (a + 1)) ((congrArg t (Fin.ext (by
          simp only [skip]; split <;> omega))).trans hj) hφ' fun q => ?_,
      onSub_eq_one c hb (φ' := φ') (by omega) (φ := skip j) (strictMono_skip j)
        (⟨i, by omega⟩ : Fin (a + 1)) ((congrArg t (Fin.ext (by
          simp only [skip]; split <;> omega))).trans hi) hφ' fun q => ?_]
    all_goals
      apply Fin.ext
      simp only [φ', skip, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
      split_ifs <;> simp at * <;> omega

theorem face_eq (hb : b.IsCoherentBelow M) {t : Fin M → I} {i j : Fin M} {e e' : Bool}
    (hi : t i = if e then 1 else 0) (hj : t j = if e' then 1 else 0) :
    face b c i e t = face b c j e' t := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact face_eq_aux c hb h hi hj
  · cases e <;> cases e' <;> simp_all [eq_comm (a := (0 : I))]
  · exact (face_eq_aux c hb h hj hi).symm

/-- The family prescribed on the boundary of the cube of times extends to the cube. -/
theorem exists_extension (hb : b.IsCoherentBelow M) (hM : M < k) :
    ∃ g : C(Fin M → I, BoxSpace k (F.src : F.hom f → F.obj u)),
      ∀ (i : Fin M) (e : Bool) (t : Fin M → I),
        (t i = if e then 1 else 0) → g t = face b c i e t := by
  classical
  let S : Fin M × Bool → Set (Fin M → I) := fun q => {t | t q.1 = if q.2 then 1 else 0}
  have hS : ∀ q, IsClosed (S q) := fun q => isClosed_eq (continuous_apply _) continuous_const
  let K := ⋃ q, S q
  let g : K → BoxSpace k (F.src : F.hom f → F.obj u) := fun t =>
    face b c (mem_iUnion.1 t.2).choose.1 (mem_iUnion.1 t.2).choose.2 t
  have hg : ∀ (t : K) i e, t.1 i = (if e then 1 else 0) → g t = face b c i e t := fun t i e h =>
    face_eq c hb (mem_iUnion.1 t.2).choose_spec h
  have hgc : Continuous g := by
    refine (locallyFinite_of_finite fun q => (Subtype.val ⁻¹' S q : Set K)).continuous
      (eq_univ_of_forall fun t => ?_) (fun q => (hS q).preimage continuous_subtype_val) fun q => ?_
    · obtain ⟨q, hq⟩ := mem_iUnion.1 t.2
      exact mem_iUnion.2 ⟨q, hq⟩
    · exact ((continuous_face b c q.1 q.2).comp continuous_subtype_val).continuousOn.congr
        fun t ht => hg t q.1 q.2 ht
  obtain ⟨g', hg'⟩ := exists_boxSpace_extension hM (isClosed_iUnion_of_finite hS) ⟨g, hgc⟩
  exact ⟨g', fun i e t h => (hg' ⟨t, mem_iUnion.2 ⟨(i, e), h⟩⟩).trans (hg _ i e h)⟩

/-- A family coherent on short chains can be changed to be coherent one length further. -/
theorem exists_step (hb : b.IsCoherentBelow M) (hM : M < k) :
    ∃ b' : ChainFamily F k, b'.IsCoherentBelow (M + 1) := by
  classical
  choose g hg using fun (u w : C) (f : u ⟶ w) (c : MorphismChain f M) =>
    exists_extension c hb hM
  let b' : ChainFamily F k := fun u w f m c =>
    if h : m = M then by subst h; exact g u w f c else b u w f m c
  have heq : ∀ (u w : C) (f : u ⟶ w) (m : ℕ) (c : MorphismChain f m), m < M →
      b' u w f m c = b u w f m c :=
    fun u w f m c h => dif_neg h.ne
  have htop : ∀ (u w : C) (f : u ⟶ w) (c : MorphismChain f M), b' u w f M c = g u w f c :=
    fun u w f c => dif_pos rfl
  refine ⟨b', fun u w f m c i t hm ht => ?_, fun u w f m c i t hm ht => ?_⟩
  · rw [heq u w f m (c.removeNth i) (by omega)]
    rcases (Nat.lt_succ_iff.1 hm).lt_or_eq with h | h
    · rw [heq u w f _ c h]; exact hb.1 u w f m c i t h ht
    · subst h
      rw [htop, hg u w f c i true t (by simpa using ht)]
      refine (onSub_congr b c rfl (fun q => ?_) _ _ t).symm
      simp only [skip, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
      split_ifs <;> simp at * <;> omega
  · rw [heq u (c.obj i) _ i (c.before i) (by omega),
      heq (c.obj i) w _ _ (c.after i) (by omega)]
    rcases (Nat.lt_succ_iff.1 hm).lt_or_eq with h | h
    · rw [heq u w f _ c h]; exact hb.2 u w f m c i t h ht
    · subst h
      rw [htop, hg u w f c i false t (by simpa using ht)]
      rfl

end

end ChainFamily

/-- In a category whose chains of non-identity morphisms have length at most `n`, a chain has
fewer than `n` intermediate objects. -/
theorem MorphismChain.length_lt {n : ℕ} (hC : HasChainsOfLengthAtMost C n) {u w : C} {f : u ⟶ w}
    {m : ℕ} (c : MorphismChain f m) : m < n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact hC 1 ![u, w] (fun i => (Subsingleton.elim 0 i) ▸ f)
      fun i => by obtain rfl := Subsingleton.elim 0 i; exact c.not_isIdentity
  obtain ⟨a, rfl⟩ : ∃ a, m = a + 1 := ⟨m - 1, by omega⟩
  let x : Fin (a + 3) → C := Fin.cons u (Fin.snoc c.obj w)
  have key : ∀ i : Fin (a + 2), ∃ e : x i.castSucc ⟶ x i.succ, ¬ IsIdentityMorphism e := by
    intro i
    induction i using Fin.cases with
    | zero =>
      rw [show x (0 : Fin (a + 2)).castSucc = u from rfl,
        show x (0 : Fin (a + 2)).succ = c.obj 0 from
          (Fin.cons_succ _ _ _).trans (Fin.snoc_castSucc (α := fun _ => C) w c.obj 0)]
      exact ⟨_, c.not_isIdentity_above 0⟩
    | succ i =>
      have hsrc : x i.succ.castSucc = c.obj i := by
        rw [← Fin.succ_castSucc]
        exact (Fin.cons_succ _ _ _).trans (Fin.snoc_castSucc (α := fun _ => C) w c.obj i)
      induction i using Fin.lastCases with
      | last =>
        rw [hsrc, show x (Fin.last a).succ.succ = w from by
          rw [Fin.succ_last]
          exact (Fin.cons_succ _ _ _).trans (Fin.snoc_last (α := fun _ => C) w c.obj)]
        exact ⟨_, c.not_isIdentity_below _⟩
      | cast i =>
        rw [hsrc, show x i.castSucc.succ.succ = c.obj i.succ from by
          rw [Fin.succ_castSucc]
          exact (Fin.cons_succ _ _ _).trans (Fin.snoc_castSucc (α := fun _ => C) w c.obj i.succ)]
        exact ⟨_, c.not_isIdentity_between Fin.castSucc_lt_succ⟩
  choose e he using key
  have := hC (a + 2) x e he
  omega

/-- A diagram in the Burnside category on a category whose chains of non-identity morphisms
have length at most `n` has a spatial refinement of each dimension at least `n`. -/
theorem BurnsideFunctor.nonempty_spatialRefinement {n : ℕ} (hC : HasChainsOfLengthAtMost C n)
    (F : BurnsideFunctor C) (hk : n ≤ k) :
    Nonempty (F.SpatialRefinement hC.hasNoIdentityComposites k) := by
  suffices ∃ b : ChainFamily F k, b.IsCoherentBelow n by
    obtain ⟨b, hb⟩ := this
    refine ⟨⟨fun {u w f m} c => b u w f m c, fun {u w f m} c i t ht a => ?_,
      fun {u w f m} c i t ht a a' h => ?_⟩⟩
    · rw [hb.1 u w f m c i t (c.length_lt hC) ht]
    · rw [hb.2 u w f m c i t (c.length_lt hC) ht]
      exact F.compBoxes_box_comp _ _ _ ⟨(a', a), h⟩
  suffices ∀ M, M ≤ n → ∃ b : ChainFamily F k, b.IsCoherentBelow M from this n le_rfl
  intro M
  induction M with
  | zero =>
    intro _
    have h : ∀ (u w : C) (f : u ⟶ w) (m : ℕ) (_ : MorphismChain f m),
        Nonempty C(Fin m → I, BoxSpace k (F.src : F.hom f → F.obj u)) := by
      intro u w f m c
      obtain ⟨g, -⟩ := exists_boxSpace_extension (s := (F.src : F.hom f → F.obj u))
        (l := m) (K := ∅) ((c.length_lt hC).trans_le hk) isClosed_empty
        ⟨fun t => t.2.elim, continuous_of_discreteTopology⟩
      exact ⟨g⟩
    exact ⟨fun u w f m c => (h u w f m c).some,
      fun _ _ _ _ _ _ _ hm => absurd hm (Nat.not_lt_zero _),
      fun _ _ _ _ _ _ _ hm => absurd hm (Nat.not_lt_zero _)⟩
  | succ M ih =>
    intro hM
    obtain ⟨b, hb⟩ := ih (by omega)
    exact ChainFamily.exists_step hb (by omega)

end LinkHomology

end Canon
