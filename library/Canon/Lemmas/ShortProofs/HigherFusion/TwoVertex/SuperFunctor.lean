import Canon.Lemmas.ShortProofs.HigherFusion.TwoVertex.Lines
import Canon.Lemmas.ShortProofs.HigherFusion.TwoVertex.Swap
import Canon.TensorCat.SuperVec
import Canon.Lemmas.TensorCat.VecG.Basic

/-!
# Super vector spaces as endomorphisms of the units of the two-vertex model

A graded basis gives an atom with a line at each state for each basis vector, with that parity
and no flux; this is a functor of the super vector spaces.

## Main definitions

* `ShortProofs.HigherFusion.TwoVertex.link`: 2-morphisms that link families of lines.
* `ShortProofs.HigherFusion.TwoVertex.superFun`: the functor.
-/

universe u

open CategoryTheory MonoidalCategory HigherFusion TensorCat groupCohomology

namespace ShortProofs.HigherFusion.TwoVertex

variable {k : Type u} [Field k] {i j : Fin 2}

section Link

variable {x y : Obj k i j} {V W : Arrow x y} {T : Type} [Fintype T]

/-- The 2-morphism that sends the line `u s t` to `w t` times the line `v s t`. -/
def link (u v : State → T → List ℕ) (w : T → k)
    (hc : ∀ s ∈ states x.bits, ∀ t, w t ≠ 0 → Compatible V.word W.word x.bits s (u s t) (v s t))
    (hu : ∀ s ∈ states x.bits, ∀ t,
      u s t ∈ basis V.word s ∧ u (shift 1 s) t = flip V.word (u s t) ∧ sign V.word (u s t) = 0)
    (hv : ∀ s ∈ states x.bits, ∀ t,
      v s t ∈ basis W.word s ∧ v (shift 1 s) t = flip W.word (v s t) ∧ sign W.word (v s t) = 0) :
    V ⟶ W where
  toFun s a b :=
    if s ∈ states x.bits then ∑ t, if u s t = a ∧ v s t = b then w t else 0 else 0
  supp s a b hne := by
    by_cases hs : s ∈ states x.bits
    · rw [if_pos hs] at hne
      obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      by_cases he : u s t = a ∧ v s t = b
      · rw [if_pos he] at ht
        obtain ⟨rfl, rfl⟩ := he
        exact hc s hs t ht
      · exact absurd (if_neg he) ht
    · exact absurd (if_neg hs) hne
  equivariant s a b hcomp := by
    have hs := hcomp.1
    have hs' : shift 1 s ∈ states x.bits := (Mat.compatible_flip hcomp).1
    rw [if_pos hs, if_pos hs', Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    obtain ⟨hu₁, hu₂, hu₃⟩ := hu s hs t
    obtain ⟨hv₁, hv₂, hv₃⟩ := hv s hs t
    rw [hu₂, hv₂]
    by_cases he : u s t = a ∧ v s t = b
    · obtain ⟨rfl, rfl⟩ := he
      rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩, hu₃, hv₃, add_zero, unitSign_zero, one_mul]
    · rw [if_neg he, mul_zero, if_neg]
      rintro ⟨e₁, e₂⟩
      exact he ⟨(flip_flip hu₁).symm.trans ((congrArg _ e₁).trans (flip_flip hcomp.2.1)),
        (flip_flip hv₁).symm.trans ((congrArg _ e₂).trans (flip_flip hcomp.2.2.1))⟩

theorem toFun_link {u v : State → T → List ℕ} {w : T → k} {hc hu hv} {s : State}
    (hs : s ∈ states x.bits) (hinj : Function.Injective (u s)) (t : T) (b : List ℕ) :
    Mat.toFun (link (V := V) (W := W) u v w hc hu hv) s (u s t) b =
      if v s t = b then w t else 0 := by
  refine (if_pos hs).trans ((Finset.sum_eq_single t ?_ ?_).trans ?_)
  · exact fun t' _ hne => if_neg fun h => hne (hinj h.1)
  · exact fun h => absurd (Finset.mem_univ t) h
  · simp

variable {U : Arrow x y} {u v : State → T → List ℕ}
  {hu : ∀ s ∈ states x.bits, ∀ t,
    u s t ∈ basis V.word s ∧ u (shift 1 s) t = flip V.word (u s t) ∧ sign V.word (u s t) = 0}
  {hv : ∀ s ∈ states x.bits, ∀ t,
    v s t ∈ basis W.word s ∧ v (shift 1 s) t = flip W.word (v s t) ∧ sign W.word (v s t) = 0}

/-- A link followed by a 2-morphism, at a linked line. -/
theorem toFun_link_comp {w : T → k} {hc} (g : W ⟶ U) {s : State} (hs : s ∈ states x.bits)
    (hinj : Function.Injective (u s)) (t : T) (b : List ℕ) :
    Mat.toFun (link (V := V) (W := W) u v w hc hu hv ≫ g) s (u s t) b =
      w t * Mat.toFun g s (v s t) b := by
  rw [toFun_comp, Finset.sum_eq_single (v s t)]
  · rw [toFun_link hs hinj, if_pos rfl]
  · intro m _ hm
    rw [toFun_link hs hinj, if_neg hm.symm, zero_mul]
  · exact fun h => absurd (hv s hs t).1 h

/-- A link between two bijective families of lines is an isomorphism. -/
def linkIso (hc : ∀ s ∈ states x.bits, ∀ t,
      Compatible V.word W.word x.bits s (u s t) (v s t))
    (hu : ∀ s ∈ states x.bits, ∀ t,
      u s t ∈ basis V.word s ∧ u (shift 1 s) t = flip V.word (u s t) ∧ sign V.word (u s t) = 0)
    (hv : ∀ s ∈ states x.bits, ∀ t,
      v s t ∈ basis W.word s ∧ v (shift 1 s) t = flip W.word (v s t) ∧ sign W.word (v s t) = 0)
    (hub : ∀ s ∈ states x.bits, Function.Injective (u s) ∧ ∀ a ∈ basis V.word s, ∃ t, u s t = a)
    (hvb : ∀ s ∈ states x.bits, Function.Injective (v s) ∧ ∀ a ∈ basis W.word s, ∃ t, v s t = a) :
    V ≅ W where
  hom := link u v (fun _ => 1) (fun s hs t _ => hc s hs t) hu hv
  inv := link v u (fun _ => 1)
    (fun s hs t _ =>
      let ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hc s hs t
      ⟨h₁, h₃, h₂, h₄.symm, h₅.symm, h₆.symm⟩) hv hu
  hom_inv_id := hom_ext' fun s a b h => by
    obtain ⟨t, rfl⟩ := (hub s h.1).2 a h.2.1
    rw [toFun_link_comp _ h.1 (hub s h.1).1, toFun_link h.1 (hvb s h.1).1, one_mul, toFun_id]
    exact if_congr (by simp [h.1, h.2.1]) rfl rfl
  inv_hom_id := hom_ext' fun s a b h => by
    obtain ⟨t, rfl⟩ := (hvb s h.1).2 a h.2.1
    rw [toFun_link_comp _ h.1 (hvb s h.1).1, toFun_link h.1 (hub s h.1).1, one_mul, toFun_id]
    exact if_congr (by simp [h.1, h.2.1]) rfl rfl

/-- The entries of a link isomorphism at a linked line. -/
theorem toFun_linkIso {hc hu hub hvb} {hv} {s : State} (hs : s ∈ states x.bits) (t : T)
    (b : List ℕ) :
    Mat.toFun (linkIso (k := k) (V := V) (W := W) (u := u) (v := v) hc hu hv hub hvb).hom s
        (u s t) b =
      if v s t = b then 1 else 0 :=
  toFun_link (hc := fun s hs t _ => hc s hs t) (hu := hu) (hv := hv) hs (hub s hs).1 t b

/-- A link isomorphism followed by a 2-morphism, at a linked line. -/
theorem linkIso_hom_comp {hc hu hub hvb} {hv} (g : W ⟶ U) {s : State} (hs : s ∈ states x.bits)
    (t : T) (b : List ℕ) :
    Mat.toFun ((linkIso (k := k) (V := V) (W := W) (u := u) (v := v) hc hu hv hub hvb).hom ≫ g) s
        (u s t) b =
      Mat.toFun g s (v s t) b :=
  (toFun_link_comp (hc := fun s hs t _ => hc s hs t) (hu := hu) (hv := hv) g hs (hub s hs).1 t
    b).trans (one_mul _)

end Link

variable (k) in
/-- The model of super vector spaces. -/
abbrev SV : Type 1 := VecG k (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle k))

/-- The parity of a basis vector. -/
def par (X : SV k) (a : X.ι) : ZMod 2 := Multiplicative.toAdd (X.deg a)

theorem par_eq {X Y : SV k} {f : X ⟶ Y} {a : X.ι} {b : Y.ι} (h : VecG.mat f a b ≠ 0) :
    par X a = par Y b :=
  congrArg Multiplicative.toAdd (not_not.1 fun hne => h (VecG.mat_eq_zero f hne))

/-- The lines of a graded basis. -/
@[reducible]
def superLines (i : Fin 2) (X : SV k) : Lines i.val i.val where
  T := {s // s ∈ states i.val} × X.ι
  start t := t.1.1
  stop t := t.1.1
  flux _ := 0
  parity t := par X t.2
  sign _ := 0
  flip t := (⟨shift 1 t.1.1, mem_states.2 (by rw [length_shift]; exact mem_states.1 t.1.2)⟩, t.2)
  length_start t := mem_states.1 t.1.2
  length_stop t := mem_states.1 t.1.2
  flip_flip t := Prod.ext (Subtype.ext (by simp [CharTwo.add_self_eq_zero])) rfl
  start_flip _ := rfl
  stop_flip _ := rfl
  flux_flip _ := rfl
  parity_flip _ := rfl
  sign_flip _ := rfl

theorem superLines_respects (i : Fin 2) (X : SV k) : (superLines i X).Respects i i :=
  fun _ => ⟨rfl, by simp⟩

variable (i) in
/-- The word of a graded basis. -/
noncomputable def superArrow (X : SV k) : Arrow (unitObj k i) (unitObj k i) :=
  (superLines i X).arrow (superLines_respects i X)

variable (i) in
/-- The line of a basis vector at a state. -/
noncomputable def line (X : SV k) (s : State) (a : X.ι) : List ℕ :=
  if h : s ∈ states i.val then [(superLines i X).code (⟨s, h⟩, a)] else []

theorem line_eq {X : SV k} {s : State} (hs : s ∈ states i.val) (a : X.ι) :
    line i X s a = [(superLines i X).code (⟨s, hs⟩, a)] :=
  dif_pos hs

theorem line_injective (X : SV k) {s : State} (hs : s ∈ states i.val) :
    Function.Injective (line i X s) := fun a b h => by
  rw [line_eq hs, line_eq hs] at h
  exact (Prod.ext_iff.1 ((superLines i X).code_injective (List.cons.inj h).1)).2

theorem length_line {X : SV k} {s : State} (hs : s ∈ states i.val) (a : X.ι) :
    (line i X s a).length = 1 := by rw [line_eq hs]; rfl

theorem line_mem {X : SV k} {s : State} (hs : s ∈ states i.val) (a : X.ι) :
    line i X s a ∈ basis (superArrow i X).word s := by
  rw [line_eq hs]
  exact (superLines i X).code_mem_basis (⟨s, hs⟩, a)

theorem exists_line {X : SV k} {s : State} (hs : s ∈ states i.val) {p : List ℕ}
    (hp : p ∈ basis (superArrow i X).word s) : ∃ a, line i X s a = p := by
  obtain ⟨⟨⟨s', hs'⟩, a⟩, rfl, rfl⟩ :=
    ((superLines i X).mem_basis_atom (mem_states.1 hs)).1 hp
  exact ⟨a, line_eq hs' a⟩

theorem line_data {X : SV k} {s : State} (hs : s ∈ states i.val) (a : X.ι) :
    endState (superArrow i X).word s (line i X s a) = s ∧
      flux (superArrow i X).word (line i X s a) = 0 ∧
      parity (superArrow i X).word (line i X s a) = par X a ∧
      sign (superArrow i X).word (line i X s a) = 0 ∧
      line i X (shift 1 s) a = flip (superArrow i X).word (line i X s a) := by
  rw [line_eq hs, line_eq (mem_states.2 (by rw [length_shift]; exact mem_states.1 hs))]
  refine ⟨(superLines i X).endState_atom (mem_states.1 hs) _, (superLines i X).flux_atom _,
    (superLines i X).parity_atom _, (superLines i X).sign_atom _, ?_⟩
  exact ((superLines i X).flip_atom (⟨s, hs⟩, a)).symm

variable (i) in
/-- The 2-morphism of a graded linear map. -/
noncomputable def superMap {X Y : SV k} (f : X ⟶ Y) : superArrow i X ⟶ superArrow i Y :=
  link (T := X.ι × Y.ι) (fun s t => line i X s t.1) (fun s t => line i Y s t.2)
    (fun t => VecG.mat f t.1 t.2)
    (fun _ hs _ ht => ⟨hs, line_mem hs _, line_mem hs _,
      (line_data hs _).1.trans (line_data hs _).1.symm,
      (line_data hs _).2.1.trans (line_data hs _).2.1.symm,
      (line_data hs _).2.2.1.trans ((par_eq ht).trans (line_data hs _).2.2.1.symm)⟩)
    (fun _ hs _ => ⟨line_mem hs _, (line_data hs _).2.2.2.2, (line_data hs _).2.2.2.1⟩)
    (fun _ hs _ => ⟨line_mem hs _, (line_data hs _).2.2.2.2, (line_data hs _).2.2.2.1⟩)

theorem toFun_superMap {X Y : SV k} (f : X ⟶ Y) {s : State} (hs : s ∈ states i.val) (a : X.ι)
    (b : Y.ι) :
    Mat.toFun (superMap i f) s (line i X s a) (line i Y s b) = VecG.mat f a b := by
  refine (if_pos hs).trans ((Finset.sum_eq_single (a, b) ?_ ?_).trans ?_)
  · exact fun t _ hne => if_neg fun h =>
      hne (Prod.ext (line_injective X hs h.1) (line_injective Y hs h.2))
  · exact fun h => absurd (Finset.mem_univ _) h
  · simp

/-- 2-morphisms out of the word of a graded basis agree when they agree on the lines. -/
theorem super_hom_ext {X : SV k} {W : Arrow (unitObj k i) (unitObj k i)}
    {φ ψ : superArrow i X ⟶ W}
    (h : ∀ s ∈ states i.val, ∀ a, ∀ q ∈ basis W.word s,
      Mat.toFun φ s (line i X s a) q = Mat.toFun ψ s (line i X s a) q) : φ = ψ :=
  hom_ext' fun s p q hc => by
    obtain ⟨a, rfl⟩ := exists_line hc.1 hc.2.1
    exact h s hc.1 a q hc.2.2.1

theorem superMap_comp {X Y Z : SV k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    superMap i (f ≫ g) = superMap i f ≫ superMap i g :=
  super_hom_ext fun s hs a q hq => by
    obtain ⟨c, rfl⟩ := exists_line hs hq
    rw [toFun_superMap _ hs, toFun_comp, VecG.mat_comp_apply]
    refine Finset.sum_bij (fun b _ => line i Y s b) (fun b _ => line_mem hs b)
      (fun b _ b' _ h => line_injective Y hs h)
      (fun p hp => (exists_line hs hp).elim fun b hb => ⟨b, Finset.mem_univ b, hb⟩) fun b _ => ?_
    rw [toFun_superMap _ hs, toFun_superMap _ hs]

theorem superMap_id (X : SV k) : superMap i (𝟙 X) = 𝟙 (superArrow i X) :=
  super_hom_ext fun s hs a q hq => by
    obtain ⟨c, rfl⟩ := exists_line hs hq
    rw [toFun_superMap _ hs, toFun_id, VecG.mat_id, Matrix.one_apply]
    exact if_congr ⟨fun h => ⟨hs, line_mem hs a, by rw [h]⟩,
      fun h => line_injective X hs h.2.2⟩ rfl rfl

variable (k i) in
/-- The functor from super vector spaces to the endomorphisms of a unit. -/
noncomputable def superFun : SV k ⥤ (gray k).EndUnit i where
  obj X := superArrow i X
  map f := superMap i f
  map_id := superMap_id
  map_comp := superMap_comp

theorem superMap_add {X Y : SV k} (f g : X ⟶ Y) :
    superMap i (f + g) = superMap i f + superMap i g :=
  super_hom_ext fun s hs a q hq => by
    obtain ⟨b, rfl⟩ := exists_line hs hq
    rw [toFun_add, toFun_superMap _ hs, toFun_superMap _ hs, toFun_superMap _ hs, VecG.mat_add,
      Matrix.add_apply]

theorem superMap_smul {X Y : SV k} (r : k) (f : X ⟶ Y) :
    superMap i (r • f) = r • superMap i f :=
  super_hom_ext fun s hs a q hq => by
    obtain ⟨b, rfl⟩ := exists_line hs hq
    rw [toFun_smul, toFun_superMap _ hs, toFun_superMap _ hs, VecG.mat_smul, Matrix.smul_apply,
      smul_eq_mul]

theorem superFun_linear (i : Fin 2) :
    (superFun k i).Additive ∧ Functor.Linear k (superFun k i) :=
  ⟨⟨fun {_ _ f g} => superMap_add f g⟩, ⟨fun {_ _} f r => superMap_smul r f⟩⟩

instance superFun_faithful (i : Fin 2) : (superFun k i).Faithful where
  map_injective {X Y f g} h := VecG.hom_ext fun a b => by
    have hs : List.replicate i.val (0 : ZMod 2) ∈ states i.val :=
      mem_states.2 List.length_replicate
    rw [← toFun_superMap (i := i) f hs a b, ← toFun_superMap (i := i) g hs a b]
    exact congrArg (fun φ : superArrow i X ⟶ superArrow i Y => Mat.toFun φ _ _ _) h

instance superFun_full (i : Fin 2) : (superFun k i).Full where
  map_surjective {X Y} φ := by
    let s₀ : State := List.replicate i.val 0
    have hs : s₀ ∈ states i.val := mem_states.2 List.length_replicate
    let φ' : superArrow i X ⟶ superArrow i Y := φ
    have hdeg : VecG.PreservesDeg X.deg Y.deg
        (Matrix.of fun a b => Mat.toFun φ' s₀ (line i X s₀ a) (line i Y s₀ b)) := by
      intro a b hne
      by_contra h
      have hp := (φ'.supp _ _ _ h).2.2.2.2.2
      rw [(line_data hs a).2.2.1, (line_data hs b).2.2.1] at hp
      exact hne (Multiplicative.toAdd.injective hp)
    refine ⟨VecG.ofMat _ hdeg, super_hom_ext fun s hs' a q hq => ?_⟩
    obtain ⟨b, rfl⟩ := exists_line hs' hq
    refine (toFun_superMap _ hs' a b).trans ?_
    rw [VecG.mat_ofMat, Matrix.of_apply]
    have hcases : s = s₀ ∨ (i.val = 1 ∧ s = shift 1 s₀) := by
      rw [mem_states] at hs'
      fin_cases i
      · exact Or.inl (List.eq_nil_of_length_eq_zero hs')
      · obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 hs'
        rcases eq_zero_or_one c with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr ⟨rfl, by simp [s₀, shift]⟩
    rcases hcases with rfl | ⟨-, rfl⟩
    · rfl
    · rw [(line_data hs a).2.2.2.2, (line_data hs b).2.2.2.2]
      by_cases hc : Compatible (superArrow i X).word (superArrow i Y).word i.val s₀
          (line i X s₀ a) (line i Y s₀ b)
      · refine Eq.trans ?_ (φ'.equivariant s₀ _ _ hc).symm
        rw [(line_data hs a).2.2.2.1, (line_data hs b).2.2.2.1, add_zero, unitSign_zero, one_mul]
      · rw [Mat.eq_zero φ' hc]
        refine (Mat.eq_zero φ' fun hn => hc ?_).symm
        have h' := Mat.compatible_flip hn
        rwa [shift_shift, CharTwo.add_self_eq_zero, shift_zero, flip_flip (line_mem hs a),
          flip_flip (line_mem hs b)] at h'

end ShortProofs.HigherFusion.TwoVertex
