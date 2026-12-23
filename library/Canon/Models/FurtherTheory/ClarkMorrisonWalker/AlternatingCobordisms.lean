/-
The category of alternately oriented cobordisms and the original theory.
-/
import Canon.Lemmas.BarNatan.DottedSpan
import Canon.Lemmas.Export.LinkHom.SeamlessFunctor
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.FaithfulRing
import Canon.Models.FurtherTheory.ClarkMorrisonWalker.DiscSmoothings

/-!
# Alternately oriented cobordisms

Circles in the disc are alternately oriented if the outermost run counterclockwise and the direction
changes at each step inwards.  The disoriented cobordisms between them, seams and all, are what the
original theory knows: reading a cobordism without seams is an equivalence from dotted cobordisms
between loops, modulo their relations, over every ring with `ω ^ 2 = -1`.  This is Theorem 4.1 of
Clark, Morrison and Walker for smoothings without end points.  Every smoothing of a link diagram is
isomorphic in the disc to one of these objects.

## Main definitions and results

* `FurtherTheory.AltCob`: the category of alternately oriented cobordisms.
* `FurtherTheory.AltCob.functor`, `AltCob.isEquivalence_functor`.
* `FurtherTheory.AltCob.exists_iso_of_link`.
-/

noncomputable section

open scoped Classical

namespace FurtherTheory

open CategoryTheory Sum BarNatan ClarkMorrisonWalker Export.LinkHom DisorientedSurface

/-! ### Morphisms between circles -/

section circles

variable {R : Type} [CommRing R] {ω : Rˣ} {S T : DisorientedSmoothing} [IsEmpty S.Source]
  [IsEmpty S.Sink] [IsEmpty T.Source] [IsEmpty T.Sink] [Fintype S.Circle] [Fintype T.Circle]

variable (R ω S T) in
/-- Discs with at most one dot under the circles of one smoothing and over those of another. -/
def discPairs (d : S.Circle → Bool) (e : T.Circle → Bool) :
    (DisCob.of S : DisCob R ω) ⟶ DisCob.of T :=
  (DisCob.ofSurface (DottedDiscs.caps (DisCob.dotsOf fun c => !d c)) :
      (DisCob.of S : DisCob R ω) ⟶ DisCob.of DisorientedSmoothing.empty) ≫
    DisCob.ofSurface (DottedDiscs.cups (DisCob.dotsOf e))

/-- Every morphism between circles is a combination of discs, whatever the seams in it. -/
theorem exists_eq_sum_discPairs (x : (DisCob.of S : DisCob R ω) ⟶ DisCob.of T) :
    ∃ a : (S.Circle → Bool) → (T.Circle → Bool) → R,
      x = ∑ d, ∑ e, a d e • discPairs R ω S T d e := by
  choose a ha using fun d : S.Circle → Bool => DisCob.exists_eq_sum_smul_cups (S := T)
    ((DisCob.ofSurface (DottedDiscs.cups (DisCob.dotsOf d)) :
      (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶ DisCob.of S) ≫ x)
  refine ⟨a, ?_⟩
  conv_lhs => rw [← Category.id_comp x, DisCob.id_eq_sum_caps_cups (S := S), Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Category.assoc, ha d, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun e _ => Linear.comp_smul _ _ _ _ _ _

/-- Over a ring with `ω ^ 2 = -1` these discs are independent. -/
theorem eq_zero_of_sum_discPairs (hω : (ω : R) ^ 2 = -1)
    {a : (S.Circle → Bool) → (T.Circle → Bool) → R}
    (h : ∑ d, ∑ e, a d e • discPairs R ω S T d e = 0) (d₀ : S.Circle → Bool)
    (e₀ : T.Circle → Bool) : a d₀ e₀ = 0 := by
  refine (DisCob.smul_id_empty_eq_zero_iff_of_sq hω _).1 ?_
  have h' := congrArg (fun z =>
    (DisCob.ofSurface (DottedDiscs.cups (DisCob.dotsOf d₀)) :
        (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶ DisCob.of S) ≫ z ≫
      DisCob.ofSurface (DottedDiscs.caps (DisCob.dotsOf fun c => !e₀ c))) h
  simp only [Limits.zero_comp, Limits.comp_zero, discPairs] at h'
  rw [← h', Preadditive.sum_comp, Preadditive.comp_sum]
  symm
  refine (Finset.sum_eq_single d₀ (fun d _ hd => ?_) (by simp)).trans ?_
  · rw [Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [Linear.smul_comp, Linear.comp_smul, Category.assoc, ← Category.assoc,
      DisCob.cups_comp_caps_not, if_neg (Ne.symm hd), Limits.zero_comp, smul_zero]
  · rw [Preadditive.sum_comp, Preadditive.comp_sum]
    refine (Finset.sum_eq_single e₀ (fun e _ he => ?_) (by simp)).trans ?_
    · rw [Linear.smul_comp, Linear.comp_smul, Category.assoc, DisCob.cups_comp_caps_not,
        if_neg he, Limits.comp_zero, Limits.comp_zero, smul_zero]
    · rw [Linear.smul_comp, Linear.comp_smul, Category.assoc, DisCob.cups_comp_caps_not,
        if_pos rfl, Category.comp_id, DisCob.cups_comp_caps_not, if_pos rfl]

end circles

namespace AltCob

variable {O O' : Smoothing 0}

/-- Loops have no marks. -/
local instance isEmpty_source_circles (O : Smoothing 0) : IsEmpty (circles O).Source :=
  inferInstanceAs (IsEmpty PEmpty)

/-- Loops have no marks. -/
local instance isEmpty_sink_circles (O : Smoothing 0) : IsEmpty (circles O).Sink :=
  inferInstanceAs (IsEmpty PEmpty)

/-- There are finitely many loops. -/
local instance fintype_circle_circles (O : Smoothing 0) : Fintype (circles O).Circle :=
  inferInstanceAs (Fintype O.Loop)

/-- Discs with dots under the loops of one smoothing and over those of another. -/
def discs (d : O.Loop → ℕ) (e : O'.Loop → ℕ) : DottedCobordism O O' :=
  DottedCobordism.disks O O' (Sum.elim Fin.elim0 (Sum.elim d e)) (by
    rintro (i | l) (j | m) h
    · exact i.elim0
    · exact i.elim0
    · exact j.elim0
    · exact congrArg (Sum.elim d e) (show l = m from h))

/-- Each of these components is a disc, of Euler characteristic one. -/
theorem weight_discs (d : O.Loop → ℕ) (e : O'.Loop → ℕ) (x : O.Loop ⊕ O'.Loop) :
    (discs d e).toCobordism.weight (inr x) = 1 := by
  have h : (discs d e).toCobordism.cls (inr x) = {inr x} := by
    ext y
    rw [Cobordism.mem_cls, Finset.mem_singleton]
    rcases y with i | y
    · exact i.elim0
    · exact ⟨fun h => congrArg inr (show x = y from h).symm, fun h => (inr_injective h).symm⟩
  show partWeight O O' 0 ((discs d e).toCobordism.cls (inr x)) = 1
  rw [h, partWeight_eq]
  simp

/-- A sum over the two parts of a family, read along an injection, is the value at its point. -/
theorem sum_ite_eq_elim {A B C M : Type} [Fintype A] [Fintype B] [AddCommMonoid M]
    {ψ : A ⊕ B → C} (hψ : Function.Injective ψ) (w : A → M) (v : B → M) (x : A ⊕ B) :
    (∑ a, if ψ (inl a) = ψ x then w a else 0) + ∑ b, (if ψ (inr b) = ψ x then v b else 0) =
      Sum.elim w v x := by
  rcases x with a | b <;> simp [hψ.eq_iff]

/-- The surface without seams of discs is made of those under the circles and those over them. -/
theorem isHomeomorphic_discs (d : O.Loop → ℕ) (e : O'.Loop → ℕ) :
    ((DottedDiscs.caps (S := circles O) d).comp
      (DottedDiscs.cups (S := circles O') e)).IsHomeomorphic (seamlessSurface (discs d e)) := by
  let f := DottedDiscs.caps (S := circles O) d
  let g := DottedDiscs.cups (S := circles O') e
  let M := seamlessSurface (discs d e)
  let _ : Fintype f.Region := (inferInstance : Fintype O.Loop)
  let _ : Fintype g.Region := (inferInstance : Fintype O'.Loop)
  let _ : Fintype (DisorientedSmoothing.empty.Source × Bool) :=
    (inferInstance : Fintype (PEmpty × Bool))
  let ψ : O.Loop ⊕ O'.Loop → M.Region := fun x => inl (Quotient.mk (discs d e).rel (inr x))
  have hψ : Function.Injective ψ := fun x y h => Quotient.exact (inl_injective h)
  have hs : Function.Surjective ψ := by
    rintro (q | c)
    · induction q using Quotient.inductionOn with
      | _ x =>
        rcases x with i | x
        · exact i.elim0
        · exact ⟨x, rfl⟩
    · exact (inferInstance : IsEmpty (0 : Multiset (ℕ × ℕ)).ToType).elim c
  let E := Equiv.ofBijective ψ ⟨hψ, hs⟩
  refine comp_isHomeomorphic_of (f := f) (g := g) (M := M) (Sum.elim id id) PEmpty.elim ψ E.symm
    (fun m => isEmptyElim m) (fun c => c.elim) (fun m => isEmptyElim m) (fun z => z.elim)
    (E.apply_symm_apply) ?_ (fun a => congrArg _ (E.symm_apply_apply a).symm)
    (fun m => isEmptyElim m) (fun m => isEmptyElim m) (fun _ => rfl) (fun _ => rfl)
    (fun z => z.elim) (fun z => z.elim) ?_ ?_
  · rintro (z | z) <;> exact z.elim
  · intro r
    obtain ⟨x, rfl⟩ := hs r
    rw [Finset.sum_eq_zero (s := (Finset.univ : Finset (DisorientedSmoothing.empty.Source × Bool)))
      fun x _ => x.1.elim, sub_zero]
    refine (weight_discs d e x).trans (Eq.trans ?_ (sum_ite_eq_elim hψ f.euler g.euler x).symm)
    rcases x with l | l <;> rfl
  · intro r
    obtain ⟨x, rfl⟩ := hs r
    exact (sum_ite_eq_elim hψ f.dots g.dots x).symm

/-! ### Morphisms between circles -/

/-- Discs with at most one dot under the loops of one smoothing and over those of another. -/
def discsOf (p : ((circles O).Circle → Bool) × ((circles O').Circle → Bool)) :
    DottedCobordism O O' :=
  discs (DisCob.dotsOf (S := circles O) fun c => !p.1 c) (DisCob.dotsOf (S := circles O') p.2)

/-- Dotted cobordisms all of whose components are discs with at most one dot are of this form. -/
theorem exists_eq_discsOf {C : DottedCobordism O O'} (h : C.IsDisks) : ∃ p, C = discsOf p := by
  refine ⟨(fun l => decide (C.dots (inr (inl l)) = 0), fun l => decide (C.dots (inr (inr l)) = 1)),
    h.eq_disks.trans (DottedCobordism.ext' (fun _ _ => Iff.rfl) (fun _ => rfl) ?_ rfl)⟩
  rintro (i | l | l)
  · exact i.elim0
  · have := (h.2 (inr (inl l))).2
    show C.dots _ = if (!decide (C.dots (inr (inl l)) = 0)) = true then 1 else 0
    by_cases h0 : C.dots (inr (inl l)) = 0
    · simp [h0]
    · simp [h0]; omega
  · have := (h.2 (inr (inr l))).2
    show C.dots _ = if decide (C.dots (inr (inr l)) = 1) = true then 1 else 0
    by_cases h0 : C.dots (inr (inr l)) = 1
    · simp [h0]
    · simp [h0]; omega

variable (R : Type) [CommRing R] (ω : Rˣ)

/-- The discs span the morphisms of the original theory. -/
theorem exists_eq_sum_smul_discsOf (f : Cob3Dotl.of R O ⟶ Cob3Dotl.of R O') :
    ∃ a : ((circles O).Circle → Bool) × ((circles O').Circle → Bool) → R,
      ∑ p, a p • Cob3Dotl.homMk R (discsOf p) = f := by
  refine Submodule.mem_span_range_iff_exists_fun R |>.1 ?_
  refine Submodule.span_mono ?_ (Cob3Dotl.mem_span_isDisks R f)
  rintro _ ⟨C, hC, rfl⟩
  obtain ⟨p, rfl⟩ := exists_eq_discsOf hC
  exact ⟨p, rfl⟩

/-- Reading cobordisms without seams is linear. -/
instance seamlessDotl_linear : (seamlessDotl R ω).Linear R where
  map_smul {X Y} f r := by
    obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor (dottedRel R 0)).map_surjective f
    exact map_smul (seamlessLinear R ω) r f

/-- A combination of discs as one of surfaces. -/
theorem map_sum_smul (a : ((circles O).Circle → Bool) × ((circles O').Circle → Bool) → R) :
    (seamlessDotl R ω).map (∑ p, a p • Cob3Dotl.homMk R (discsOf p)) =
      ∑ d, ∑ e, a (d, e) • discPairs R ω (circles O) (circles O') d e := by
  rw [Functor.map_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
  rw [Functor.map_smul]
  exact congrArg (a (d, e) • ·) ((seamlessDotl_map_homMk R ω _).trans
    (SplitSlide.ofSurface_comp (isHomeomorphic_discs _ _)).symm)

/-- Between circles every disoriented cobordism comes from the original theory. -/
instance seamlessDotl_full : (seamlessDotl R ω).Full where
  map_surjective {X Y} x := by
    obtain ⟨a, ha⟩ := exists_eq_sum_discPairs
      (S := circles (Cob3Dotl.smoothing R X)) (T := circles (Cob3Dotl.smoothing R Y)) x
    exact ⟨_, (map_sum_smul R ω fun p => a p.1 p.2).trans ha.symm⟩

/-- Over a ring with `ω ^ 2 = -1` no morphism of the original theory is lost. -/
theorem eq_zero_of_map_eq_zero (hω : (ω : R) ^ 2 = -1) {f : Cob3Dotl.of R O ⟶ Cob3Dotl.of R O'}
    (h : (seamlessDotl R ω).map f = 0) : f = 0 := by
  obtain ⟨a, rfl⟩ := exists_eq_sum_smul_discsOf R f
  rw [map_sum_smul] at h
  have h0 := eq_zero_of_sum_discPairs (S := circles O) (T := circles O')
    (a := fun d e => a (d, e)) hω h
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [show a p = 0 from h0 p.1 p.2, zero_smul]

/-- Over a ring with `ω ^ 2 = -1` reading cobordisms without seams is faithful. -/
theorem seamlessDotl_faithful (hω : (ω : R) ^ 2 = -1) : (seamlessDotl R ω).Faithful where
  map_injective {X Y _ _} h := sub_eq_zero.1 <| eq_zero_of_map_eq_zero R ω hω
    (O := Cob3Dotl.smoothing R X) (O' := Cob3Dotl.smoothing R Y) <|
      (Functor.map_sub _).trans (sub_eq_zero.2 h)

end AltCob

/-! ### The category -/

/-- A smoothing in the disc is **alternately oriented** if it consists of circles without marks that
run in the direction of the disc: counterclockwise if they are outermost, and each time the other
way at the next depth. -/
structure DiscSmoothing.IsAlternating (P : DiscSmoothing) : Prop where
  isEmpty_source : IsEmpty P.smoothing.Source
  isEmpty_sink : IsEmpty P.smoothing.Sink
  along_circle : ∀ c, P.along (inl c) = true

variable (R : Type) [CommRing R] (ω : Rˣ)

/-- Between alternately oriented smoothings every disoriented cobordism respects the disc. -/
theorem DiscSmoothing.IsAlternating.homs_eq_top {P Q : DiscSmoothing} (hP : P.IsAlternating)
    (hQ : Q.IsAlternating) : P.homs Q R ω = ⊤ :=
  have := hP.isEmpty_source
  have := hP.isEmpty_sink
  have := hQ.isEmpty_source
  have := hQ.isEmpty_sink
  homs_eq_top_of_isEmpty

/-- The category of **alternately oriented cobordisms**: all disoriented cobordisms of the disc
between alternately oriented smoothings. -/
abbrev AltCob : Type 1 :=
  ObjectProperty.FullSubcategory fun X : DiscCob R ω => X.smoothing.IsAlternating

namespace AltCob

/-- The loops of a smoothing in the disc, oriented alternately. -/
def orient (O : Smoothing 0) : DiscSmoothing where
  smoothing := circles O
  along _ := true
  along_mark m := isEmptyElim m
  along_interval x := (isEmpty_source_circles O).elim x.1

/-- They are alternately oriented. -/
theorem isAlternating_orient (O : Smoothing 0) : (orient O).IsAlternating :=
  ⟨isEmpty_source_circles O, isEmpty_sink_circles O, fun _ => rfl⟩

/-- **Orienting alternately**: the loops of a smoothing in the disc get the alternating orientation,
and a cobordism is read as one without seams. -/
def functor : Cob3Dotl R 0 ⥤ AltCob R ω where
  obj X := ⟨.of R ω (orient (Cob3Dotl.smoothing R X)), isAlternating_orient _⟩
  map f := ObjectProperty.homMk ⟨(seamlessDotl R ω).map f,
    (isAlternating_orient _).homs_eq_top R ω (isAlternating_orient _) ▸ Submodule.mem_top⟩
  map_id X := ObjectProperty.hom_ext _ (Subtype.ext ((seamlessDotl R ω).map_id X))
  map_comp f g := ObjectProperty.hom_ext _ (Subtype.ext ((seamlessDotl R ω).map_comp f g))

/-- Circles without marks are isomorphic in the disc to alternately oriented ones, however they
run. -/
theorem exists_iso_orient (P : DiscSmoothing) [IsEmpty P.smoothing.Source]
    [IsEmpty P.smoothing.Sink] :
    ∃ O : Smoothing 0, Nonempty (DiscCob.of R ω (orient O) ≅ DiscCob.of R ω P) := by
  let _ : Fintype P.smoothing.Circle := Fintype.ofFinite _
  let O : Smoothing 0 :=
    { pair := Fin.elim0
      pair_pair := fun i => i.elim0
      pair_ne := fun i => i.elim0
      noncrossing := fun i => i.elim0
      Loop := P.smoothing.Circle }
  have : IsEmpty (orient O).smoothing.Source := isEmpty_source_circles O
  have : IsEmpty (orient O).smoothing.Sink := isEmpty_sink_circles O
  let σ : SmoothingIso (orient O).smoothing P.smoothing :=
    ⟨Equiv.refl _, Equiv.equivOfIsEmpty _ _, Equiv.equivOfIsEmpty _ _, fun s => isEmptyElim s⟩
  have h₁ : (orient O).homs P R ω = ⊤ := DiscSmoothing.homs_eq_top_of_isEmpty
  have h₂ : P.homs (orient O) R ω = ⊤ := DiscSmoothing.homs_eq_top_of_isEmpty
  exact ⟨O, ⟨DiscCob.isoOfMem (DisCob.smoothingIso σ) (h₁ ▸ Submodule.mem_top)
    (h₂ ▸ Submodule.mem_top)⟩⟩

/-- Every alternately oriented cobordism comes from one without seams. -/
instance functor_full : (functor R ω).Full where
  map_surjective x := by
    obtain ⟨f, hf⟩ := (seamlessDotl R ω).map_surjective x.hom.1
    exact ⟨f, ObjectProperty.hom_ext _ (Subtype.ext hf)⟩

/-- Every alternately oriented smoothing is a family of loops. -/
instance functor_essSurj : (functor R ω).EssSurj where
  mem_essImage X := by
    have := X.property.isEmpty_source
    have := X.property.isEmpty_sink
    obtain ⟨O, ⟨e⟩⟩ := exists_iso_orient R ω X.obj.smoothing
    exact ⟨Cob3Dotl.of R O, ⟨ObjectProperty.isoMk _ e⟩⟩

variable {R ω} in
/-- **Theorem 4.1 without end points**: over a ring with `ω ^ 2 = -1` the original theory is that of
alternately oriented cobordisms. -/
theorem isEquivalence_functor (hω : (ω : R) ^ 2 = -1) : (functor R ω).IsEquivalence where
  faithful := ⟨fun h => (seamlessDotl_faithful R ω hω).map_injective
    (congrArg (fun x => x.hom.1) h)⟩

/-- **Smoothings of link diagrams are alternately oriented** up to isomorphism in the disc. -/
theorem exists_iso_of_link {D : Diagram.PD} {o : D.Orientation} {s : D.State} {P : DiscSmoothing}
    (hP : P.smoothing = D.disorientedSmoothing o s) :
    ∃ Q : DiscSmoothing, Q.IsAlternating ∧ Nonempty (DiscCob.of R ω P ≅ DiscCob.of R ω Q) := by
  obtain ⟨Q, h₁, h₂, ⟨e⟩⟩ := DiscCob.exists_iso_isEmpty (R := R) (ω := ω) _ P rfl
    (hP ▸ FurtherTheory.exists_markPotential D o s)
  obtain ⟨O, ⟨e'⟩⟩ := exists_iso_orient R ω Q
  exact ⟨orient O, isAlternating_orient O, ⟨e.trans e'.symm⟩⟩

end AltCob

end FurtherTheory
