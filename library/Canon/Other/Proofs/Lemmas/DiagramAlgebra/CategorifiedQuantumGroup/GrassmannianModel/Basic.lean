import Canon.Other.Proofs.DiagramAlgebra.CategorifiedQuantumGroup.Relations
import Canon.Other.Proofs.QuantumGroup.Sl2RootDatum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# The Grassmannian model of the categorified quantum group of `sl₂`

The fixed points of a torus on the Grassmannians of an `N`-element set, with the fractions of their
equivariant parameters as scalars: the regions of weight `2 k - N` carry the `k`-element subsets
`S` of `Fin N`, an upward strand adds an element and a downward one removes it, and a 1-morphism
has as basis the labellings of its strands by these elements, the rightmost subset being fixed.
Dots multiply by the parameter of their label and crossings are divided differences. The
parameters may be any injective family in a field.

## Main definitions

* `Canon.CategorifiedQuantumGroup.GrassmannianModel.space`: the labellings of a sequence.
* `Canon.CategorifiedQuantumGroup.GrassmannianModel.act`: the action of combinations of diagrams.

## Main statements

* `act_mem`, `act_whisker`, `sliceMap_interchange`.
-/

noncomputable section

namespace Canon

namespace CategorifiedQuantumGroup

namespace GrassmannianModel

open Generator SignedIndex
open GradedTwoQuiver hiding degree source target

variable {N : ℕ}

/-- The subset to the left of a strand with the given sign and label. -/
def step : SignedIndex (Fin 1) → Fin N → Finset (Fin N) → Finset (Fin N)
  | .pos _, a, S => insert a S
  | .neg _, a, S => S.erase a

/-- The condition on the label of a strand with the subset `S` to its right. -/
def CanStep : SignedIndex (Fin 1) → Fin N → Finset (Fin N) → Prop
  | .pos _, a, S => a ∉ S
  | .neg _, a, S => a ∈ S

/-- The subset to the left of a labelled sequence whose rightmost subset is `S`. -/
def region (S : Finset (Fin N)) : SignedSequence (Fin 1) → List (Fin N) → Finset (Fin N)
  | s :: w, a :: c => step s a (region S w c)
  | _, _ => S

/-- A labelling of the strands of a sequence with rightmost subset `S`. -/
def IsState (S : Finset (Fin N)) : SignedSequence (Fin 1) → List (Fin N) → Prop
  | [], [] => True
  | s :: w, a :: c => IsState S w c ∧ CanStep s a (region S w c)
  | _, _ => False

variable {S : Finset (Fin N)}

lemma IsState.length_eq :
    ∀ {w : SignedSequence (Fin 1)} {c : List (Fin N)}, IsState S w c → c.length = w.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [IsState.length_eq h.1]

/-- The subset to the left of two labelled sequences side by side. -/
lemma region_append : ∀ {u : SignedSequence (Fin 1)} {p : List (Fin N)}
    (v : SignedSequence (Fin 1)) (q : List (Fin N)), p.length = u.length →
      region S (u ++ v) (p ++ q) = region (region S v q) u p
  | [], [], v, q, _ => by cases v <;> cases q <;> rfl
  | _ :: u, _ :: p, v, q, h => by
    simp [region, region_append (u := u) (p := p) v q (by simpa using h)]

/-- A labelling of two sequences side by side is one of each. -/
lemma isState_append : ∀ {u : SignedSequence (Fin 1)} {p : List (Fin N)}
    (v : SignedSequence (Fin 1)) (q : List (Fin N)), p.length = u.length →
      (IsState S (u ++ v) (p ++ q) ↔ IsState S v q ∧ IsState (region S v q) u p)
  | [], [], v, q, _ => by simp [IsState]
  | _ :: u, _ :: p, v, q, h => by
    have h' : p.length = u.length := by simpa using h
    simp [IsState, isState_append (u := u) (p := p) v q h', region_append v q h', and_assoc]

/-- A labelling of `u ++ w ++ v` splits into its three parts. -/
lemma exists_split {u w v : SignedSequence (Fin 1)} {c : List (Fin N)}
    (h : IsState S (u ++ w ++ v) c) :
    ∃ p m q, c = p ++ m ++ q ∧ p.length = u.length ∧ m.length = w.length ∧ q.length = v.length ∧
      IsState S v q ∧ IsState (region S v q) w m ∧
        IsState (region (region S v q) w m) u p := by
  have hl := h.length_eq
  simp only [List.length_append] at hl
  refine ⟨c.take u.length, (c.drop u.length).take w.length, (c.drop u.length).drop w.length,
    ?_, by simp; omega, by simp; omega, by simp; omega, ?_⟩
  · rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
  · rw [← List.take_append_drop u.length c, ← List.take_append_drop w.length (c.drop u.length),
      List.append_assoc, isState_append _ _ (by simp; omega),
      isState_append _ _ (by simp; omega), region_append _ _ (by simp; omega)] at h
    exact ⟨h.1.1, h.1.2, h.2⟩

/-- The weight of the subset to the left of a labelled sequence. -/
lemma IsState.weight_region : ∀ {w : SignedSequence (Fin 1)} {c : List (Fin N)},
    IsState S w c →
      2 * ((region S w c).card : ℤ) = 2 * S.card + sl2RootDatum.seqWeight w
  | [], [], _ => by simp [region]
  | .pos i :: w, a :: c, h => by
    have := IsState.weight_region h.1
    rw [region, step, Finset.card_insert_of_notMem h.2]
    obtain rfl : i = 0 := Subsingleton.elim _ _
    simp [sl2RootDatum] at *
    omega
  | .neg i :: w, a :: c, h => by
    have := IsState.weight_region h.1
    have hc : a ∈ region S w c := h.2
    have hpos := Finset.card_pos.2 ⟨a, hc⟩
    rw [region, step, Finset.card_erase_of_mem hc, Nat.cast_sub hpos]
    obtain rfl : i = 0 := Subsingleton.elim _ _
    simp [sl2RootDatum] at this ⊢
    omega

variable {K : Type*} [Field K] (x : Fin N → K)

/-- The weight of the edge from `R` to `insert a R`: the quotient of the products of the
differences of `x a` with the parameters above and below the edge. -/
def edgeWeight (R : Finset (Fin N)) (a : Fin N) : K :=
  (∏ t ∈ (insert a R)ᶜ, (x a - x t)) / ∏ t ∈ R, (x a - x t)

/-- The value of a generator on a labelling, `S` being the subset to its right. -/
def genValue (S : Finset (Fin N)) : Generator (Fin 1) → List (Fin N) → (List (Fin N) →₀ K)
  | dot _, [a] => Finsupp.single [a] (x a)
  | crossUp _ _, [a, b] =>
    Finsupp.single [a, b] (x a - x b)⁻¹ + Finsupp.single [b, a] (x a - x b)⁻¹
  | crossDown _ _, [a, b] =>
    Finsupp.single [a, b] (x b - x a)⁻¹ + Finsupp.single [b, a] (x a - x b)⁻¹
  | cup (.pos _), [] => ∑ a ∈ S, Finsupp.single [a, a] (edgeWeight x (S.erase a) a)
  | cup (.neg _), [] => ∑ a ∈ Sᶜ, Finsupp.single [a, a] 1
  | cap (.pos _), [a, b] => if a = b then Finsupp.single [] 1 else 0
  | cap (.neg _), [a, b] => if a = b then Finsupp.single [] (edgeWeight x S a)⁻¹ else 0
  | _, _ => 0

/-- Placing a middle part between fixed outer parts. -/
def place (p q : List (Fin N)) : (List (Fin N) →₀ K) →ₗ[K] List (Fin N) →₀ K :=
  Finsupp.lmapDomain K K fun m => p ++ m ++ q

lemma place_single (p q m : List (Fin N)) (e : K) :
    place p q (Finsupp.single m e) = Finsupp.single (p ++ m ++ q) e := by
  simp [place]

/-- Placing in two steps is placing in one. -/
lemma place_place (p q p' q' : List (Fin N)) (f : List (Fin N) →₀ K) :
    place p q (place p' q' f) = place (p ++ p') (q' ++ q) f := by
  simp only [place, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
  congr 1
  funext m
  simp

/-- The combinations of labellings of a sequence. -/
def space (S : Finset (Fin N)) (w : SignedSequence (Fin 1)) :
    Submodule K (List (Fin N) →₀ K) :=
  Finsupp.supported K K {c | IsState S w c}

/-- The combinations of labellings of a sequence with the given subset to its left. -/
def spaceTo (S T : Finset (Fin N)) (w : SignedSequence (Fin 1)) :
    Submodule K (List (Fin N) →₀ K) :=
  Finsupp.supported K K {c | IsState S w c ∧ region S w c = T}

variable {x}

lemma single_mem_space {w : SignedSequence (Fin 1)} {c : List (Fin N)} (h : IsState S w c)
    (e : K) : Finsupp.single c e ∈ space S w :=
  Finsupp.single_mem_supported K e h

/-- A generator keeps the subsets on both sides. -/
lemma genValue_mem {g : Generator (Fin 1)} {m : List (Fin N)} (h : IsState S g.source m) :
    genValue x S g m ∈ spaceTo S (region S g.source m) g.target := by
  have hl := h.length_eq
  rcases g with (i | i) | ⟨i, j⟩ | ⟨i, j⟩ | (i | i) | (i | i) <;>
    simp only [source, List.length_cons, List.length_nil] at hl h
  · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hl
    exact Finsupp.single_mem_supported K _ ⟨h, rfl⟩
  · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hl
    exact Finsupp.single_mem_supported K _ ⟨h, rfl⟩
  · obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hl
    obtain ⟨⟨-, hb⟩, ha⟩ := h
    simp only [region, step, CanStep, Finset.mem_insert, not_or] at ha hb
    refine add_mem (Finsupp.single_mem_supported K _ ⟨⟨⟨trivial, hb⟩, ?_⟩, rfl⟩)
      (Finsupp.single_mem_supported K _ ⟨⟨⟨trivial, ha.2⟩, ?_⟩, ?_⟩)
    · simpa [region, step, CanStep, Finset.mem_insert] using ha
    · simp [region, step, CanStep, Ne.symm ha.1, hb]
    · simp [source, target, region, step, Finset.insert_comm]
  · obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hl
    obtain ⟨⟨-, hb⟩, ha⟩ := h
    simp only [region, step, CanStep, Finset.mem_erase] at ha hb
    refine add_mem (Finsupp.single_mem_supported K _ ⟨⟨⟨trivial, hb⟩, ?_⟩, rfl⟩)
      (Finsupp.single_mem_supported K _ ⟨⟨⟨trivial, ha.2⟩, ?_⟩, ?_⟩)
    · simpa [region, step, CanStep, Finset.mem_erase] using ha
    · simp [region, step, CanStep, Ne.symm ha.1, hb]
    · simp [source, target, region, step, Finset.erase_right_comm]
  · obtain rfl := List.length_eq_zero_iff.1 hl
    refine Submodule.sum_mem _ fun a ha => Finsupp.single_mem_supported K _ ?_
    simp [target, source, IsState, region, step, CanStep, ha]
  · obtain rfl := List.length_eq_zero_iff.1 hl
    refine Submodule.sum_mem _ fun a ha => Finsupp.single_mem_supported K _ ?_
    rw [Finset.mem_compl] at ha
    simp [target, source, IsState, region, step, CanStep, ha]
  · obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hl
    obtain ⟨⟨-, hb⟩, -⟩ := h
    simp only [genValue]
    split_ifs with hab
    · subst hab
      refine Finsupp.single_mem_supported K _ ⟨trivial, ?_⟩
      simp [CanStep, region] at hb
      simp [source, target, region, step, hb]
    · exact zero_mem _
  · obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hl
    obtain ⟨⟨-, hb⟩, -⟩ := h
    simp only [genValue]
    split_ifs with hab
    · subst hab
      refine Finsupp.single_mem_supported K _ ⟨trivial, ?_⟩
      simp [CanStep, region] at hb
      simp [source, target, region, step, hb]
    · exact zero_mem _

variable (x)

/-- The value of a slice, as a linear map. -/
def sliceMap (S : Finset (Fin N)) (s : (quiver sl2RootDatum).Slice) :
    Module.End K (List (Fin N) →₀ K) :=
  Finsupp.linearCombination K fun c =>
    place (c.take s.left.length) (c.drop (s.left.length + (Generator.source s.gen).length))
      (genValue x (region S s.right (c.drop (s.left.length + (Generator.source s.gen).length))) s.gen
        ((c.drop s.left.length).take (Generator.source s.gen).length))

/-- A slice acts on a labelling through the value of its generator. -/
lemma sliceMap_single (l r : SignedSequence (Fin 1)) (g : Generator (Fin 1))
    {p m : List (Fin N)} (q : List (Fin N)) (hp : p.length = l.length)
    (hm : m.length = g.source.length) (e : K) :
    sliceMap x S ⟨l, g, r⟩ (Finsupp.single (p ++ m ++ q) e) =
      e • place p q (genValue x (region S r q) g m) := by
  rw [sliceMap, Finsupp.linearCombination_single]
  simp only
  rw [List.append_assoc, List.take_left' hp, List.drop_left' hp, List.take_left' hm,
    ← List.drop_drop, List.drop_left' hp, List.drop_left' hm]

variable (k : Type*) [CommRing k] [Algebra k K]

/-- The model as a homomorphism to the opposite of the endomorphisms. -/
def eval (S : Finset (Fin N)) :
    (quiver sl2RootDatum).DiagramAlgebra k →ₐ[k] (Module.End K (List (Fin N) →₀ K))ᵐᵒᵖ :=
  MonoidAlgebra.lift k _ (FreeMonoid (quiver sl2RootDatum).Slice)
    (FreeMonoid.lift fun s => MulOpposite.op (sliceMap x S s))

variable {k}

/-- The action of a combination of diagrams, the lower factor acting first. -/
def act (S : Finset (Fin N)) (a : (quiver sl2RootDatum).DiagramAlgebra k) :
    Module.End K (List (Fin N) →₀ K) :=
  (eval x k S a).unop

lemma act_mul (a b : (quiver sl2RootDatum).DiagramAlgebra k) (f : List (Fin N) →₀ K) :
    act x S (a * b) f = act x S b (act x S a f) := by
  simp [act]

@[simp] lemma act_one : act (k := k) x S 1 = 1 := by simp [act]

@[simp] lemma act_zero : act x S (0 : (quiver sl2RootDatum).DiagramAlgebra k) = 0 := by simp [act]

lemma act_add (a b : (quiver sl2RootDatum).DiagramAlgebra k) :
    act x S (a + b) = act x S a + act x S b := by simp [act]

lemma act_sub (a b : (quiver sl2RootDatum).DiagramAlgebra k) :
    act x S (a - b) = act x S a - act x S b := by simp [act]

lemma act_neg (a : (quiver sl2RootDatum).DiagramAlgebra k) : act x S (-a) = -act x S a := by
  simp [act]

lemma act_sum {ι : Type*} (s : Finset ι) (a : ι → (quiver sl2RootDatum).DiagramAlgebra k) :
    act x S (∑ i ∈ s, a i) = ∑ i ∈ s, act x S (a i) := by
  simp [act]

lemma act_smul (e : k) (a : (quiver sl2RootDatum).DiagramAlgebra k) :
    act x S (e • a) = e • act x S a := by
  simp [act]

lemma act_pow (a : (quiver sl2RootDatum).DiagramAlgebra k) (n : ℕ) :
    act x S (a ^ n) = act x S a ^ n := by
  simp [act]

lemma act_slice (l : SignedSequence (Fin 1)) (g : Generator (Fin 1))
    (r : SignedSequence (Fin 1)) :
    act x S ((quiver sl2RootDatum).slice k l g r) = sliceMap x S ⟨l, g, r⟩ := by
  simp [act, eval, slice, MonoidAlgebra.lift_single]

lemma act_of_mul (s : (quiver sl2RootDatum).Slice)
    (p : FreeMonoid (quiver sl2RootDatum).Slice) (f : List (Fin N) →₀ K) :
    act x S (MonoidAlgebra.single (FreeMonoid.of s * p) (1 : k)) f =
      act x S (MonoidAlgebra.single p (1 : k)) (sliceMap x S s f) := by
  simp [act, eval, MonoidAlgebra.lift_single]

/-- Two linear maps on combinations of labellings agree once they agree on each labelling. -/
lemma eq_on_space {V : Type*} [AddCommGroup V] [Module K V]
    {φ ψ : (List (Fin N) →₀ K) →ₗ[K] V} {w : SignedSequence (Fin 1)}
    (h : ∀ c, IsState S w c → φ (Finsupp.single c 1) = ψ (Finsupp.single c 1))
    {f : List (Fin N) →₀ K} (hf : f ∈ space S w) : φ f = ψ f := by
  rw [space, Finsupp.supported_eq_span_single] at hf
  induction hf using Submodule.span_induction with
  | zero => simp
  | add e e' _ _ h₁ h₂ => simp [h₁, h₂]
  | smul a e _ h₁ => simp [h₁]
  | mem e he =>
    obtain ⟨c, hc, rfl⟩ := he
    exact h c hc

/-- A slice sends labellings of its bottom to combinations of labellings of its top. -/
lemma sliceMap_mem {s : (quiver sl2RootDatum).Slice} {f : List (Fin N) →₀ K}
    (hf : f ∈ space S s.source) : sliceMap x S s f ∈ space S s.target := by
  rw [space, Finsupp.supported_eq_span_single] at hf
  induction hf using Submodule.span_induction with
  | zero => simp
  | add e e' _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul a e _ h => rw [map_smul]; exact Submodule.smul_mem _ a h
  | mem e he =>
    obtain ⟨c, hc, rfl⟩ := he
    obtain ⟨l, g, r⟩ := s
    obtain ⟨p, m, q, rfl, hp, hm, hq, hq', hm', hp'⟩ :=
      exists_split (u := l) (w := g.source) (v := r) hc
    rw [sliceMap_single x l r g q hp hm, one_smul]
    have hv := genValue_mem (x := x) hm'
    rw [spaceTo, Finsupp.mem_supported] at hv
    rw [space, Finsupp.mem_supported]
    classical
    intro d hd
    obtain ⟨d', hd', rfl⟩ := Finset.mem_image.1
      (Finsupp.mapDomain_support (f := fun m => p ++ m ++ q) (Finset.mem_coe.1 hd))
    obtain ⟨h₁, h₂⟩ := hv hd'
    show IsState S (l ++ g.target ++ r) (p ++ d' ++ q)
    rw [List.append_assoc, List.append_assoc, isState_append _ _ hp,
      isState_append _ _ h₁.length_eq, region_append _ _ h₁.length_eq, h₂]
    exact ⟨⟨hq', h₁⟩, hp'⟩

/-- A combination of diagrams sends labellings of its bottom to combinations of those of its
top. -/
lemma act_mem {w w' : SignedSequence (Fin 1)} {a : (quiver sl2RootDatum).DiagramAlgebra k}
    (ha : a ∈ (quiver sl2RootDatum).diagrams k w w') {f : List (Fin N) →₀ K}
    (hf : f ∈ space S w) : act x S a f ∈ space S w' := by
  rw [diagrams, MonoidAlgebra.supported_eq_span_single] at ha
  induction ha using Submodule.span_induction with
  | zero => simp
  | add e e' _ _ h h' => rw [act_add, LinearMap.add_apply]; exact add_mem h h'
  | smul n e _ h =>
    rw [act_smul, LinearMap.smul_apply, ← algebraMap_smul K n (act x S e f)]
    exact Submodule.smul_mem _ _ h
  | mem e he =>
    obtain ⟨p, hp, rfl⟩ := he
    induction p using FreeMonoid.recOn generalizing w f with
    | one =>
      obtain rfl : w = w' := hp
      simpa [← MonoidAlgebra.one_def] using hf
    | of_mul s p ih =>
      obtain ⟨rfl, hp⟩ : w = s.source ∧ IsDiagram s.target (FreeMonoid.toList p) w' := hp
      rw [act_of_mul]
      exact ih (sliceMap_mem x hf) hp

/-- Outer labels are carried along by a whiskered combination. -/
lemma act_whisker {u v w w' : SignedSequence (Fin 1)}
    {a : (quiver sl2RootDatum).DiagramAlgebra k}
    (ha : a ∈ (quiver sl2RootDatum).diagrams k w w') {p q : List (Fin N)}
    (hp : p.length = u.length)
    {f : List (Fin N) →₀ K} (hf : f ∈ space (region S v q) w) :
    act x S ((quiver sl2RootDatum).whisker k u v a) (place p q f) =
      place p q (act x (region S v q) a f) := by
  rw [diagrams, MonoidAlgebra.supported_eq_span_single] at ha
  induction ha using Submodule.span_induction with
  | zero => simp
  | add e e' _ _ h h' => simp [act_add, h, h']
  | smul n e _ h =>
    simp only [map_smul, act_smul, LinearMap.smul_apply, h, LinearMap.map_smul_of_tower]
  | mem e he =>
    obtain ⟨t, ht, rfl⟩ := he
    rw [whisker_single]
    induction t using FreeMonoid.recOn generalizing w f with
    | one => simp [← MonoidAlgebra.one_def]
    | of_mul s t ih =>
      obtain ⟨rfl, ht⟩ : w = s.source ∧ IsDiagram s.target (FreeMonoid.toList t) w' := ht
      rw [map_mul, FreeMonoid.map_of, act_of_mul, act_of_mul,
        ← ih (w := s.target) (sliceMap_mem x hf) ht]
      congr 1
      refine eq_on_space (φ := (sliceMap x S (s.whisker u v)).comp (place p q))
        (ψ := (place p q).comp (sliceMap x (region S v q) s)) (fun c hc => ?_) hf
      obtain ⟨l, g, r⟩ := s
      obtain ⟨p', m, q', rfl, hl, hm, hq', -⟩ :=
        exists_split (u := l) (w := g.source) (v := r) hc
      simp only [LinearMap.comp_apply, place_single, sliceMap_single x l r g q' hl hm,
        one_smul, place_place]
      rw [show p ++ (p' ++ m ++ q') ++ q = (p ++ p') ++ m ++ (q' ++ q) by simp, Slice.whisker,
        sliceMap_single x (u ++ l) (r ++ v) g (q' ++ q) (by simp [hp, hl]) hm, one_smul,
        region_append _ _ hq']


/-- Slices with separated windows commute. -/
lemma sliceMap_interchange (g h : Generator (Fin 1)) (w : SignedSequence (Fin 1))
    {c : List (Fin N)} (hc : IsState S (g.source ++ w ++ h.source) c) :
    sliceMap x S ⟨g.target ++ w, h, []⟩
        (sliceMap x S ⟨[], g, w ++ h.source⟩ (Finsupp.single c 1)) =
      sliceMap x S ⟨[], g, w ++ h.target⟩
        (sliceMap x S ⟨g.source ++ w, h, []⟩ (Finsupp.single c 1)) := by
  obtain ⟨A, Q, B, rfl, hA, hQ, hB, hB', hQ', hA'⟩ := exists_split hc
  set R := region S h.source B with hR
  set R' := region R w Q with hR'
  have hg := genValue_mem (x := x) hA'
  have hh := genValue_mem (x := x) hB'
  rw [spaceTo, Finsupp.mem_supported] at hg hh
  set F := genValue x R' g A with hF
  set H := genValue x S h B with hH
  have e₁ : sliceMap x S ⟨[], g, w ++ h.source⟩ (Finsupp.single (A ++ Q ++ B) 1) =
      place [] (Q ++ B) F := by
    rw [show A ++ Q ++ B = [] ++ A ++ (Q ++ B) by simp,
      sliceMap_single x _ _ g (Q ++ B) rfl hA, one_smul, region_append _ _ hQ]
  have e₂ : sliceMap x S ⟨g.source ++ w, h, []⟩ (Finsupp.single (A ++ Q ++ B) 1) =
      place (A ++ Q) [] H := by
    rw [show A ++ Q ++ B = (A ++ Q) ++ B ++ [] by simp,
      sliceMap_single x _ _ h [] (by simp [hA, hQ]) hB, one_smul]
    rfl
  calc _ = F.sum fun A' a => H.sum fun B' b => Finsupp.single (A' ++ Q ++ B') (a * b) := ?_
    _ = H.sum fun B' b => F.sum fun A' a => Finsupp.single (A' ++ Q ++ B') (a * b) :=
      Finsupp.sum_comm _ _ _
    _ = _ := ?_
  · rw [e₁, place, Finsupp.lmapDomain_apply, Finsupp.mapDomain, map_finsuppSum]
    refine Finsupp.sum_congr fun A' hA'' => ?_
    have hl := ((hg (Finset.mem_coe.2 hA'')).1).length_eq
    rw [show [] ++ A' ++ (Q ++ B) = (A' ++ Q) ++ B ++ [] by simp,
      sliceMap_single x _ _ h [] (by simp [hl, hQ]) hB, place, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain, Finsupp.smul_sum]
    exact Finsupp.sum_congr fun B' _ => by simp [Finsupp.smul_single, region]
  · rw [e₂, place, Finsupp.lmapDomain_apply, Finsupp.mapDomain, map_finsuppSum]
    refine Finsupp.sum_congr fun B' hB'' => ?_
    obtain ⟨h₁, h₂⟩ := hh (Finset.mem_coe.2 hB'')
    rw [show A ++ Q ++ B' ++ [] = [] ++ A ++ (Q ++ B') by simp,
      sliceMap_single x _ _ g (Q ++ B') rfl hA, region_append _ _ hQ, h₂, ← hR, ← hR', ← hF,
      place, Finsupp.lmapDomain_apply, Finsupp.mapDomain, Finsupp.smul_sum]
    exact Finsupp.sum_congr fun A' _ => by simp [Finsupp.smul_single, mul_comm]

end GrassmannianModel

end CategorifiedQuantumGroup

end Canon
