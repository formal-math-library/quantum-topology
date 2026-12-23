import Canon.Lemmas.DerivedGeometry.BaseChange.StrictPullback
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.PowerWeights
import Canon.Lemmas.SatakeTheory.Unique.TrivialPush.Proofs.CounitBaseChange
import Canon.Lemmas.SatakeTheory.Unique.TrivialPush.Proofs.PrestackProducts

/-!
# Counits over independent values are counits together

Let `p : E ⟶ W` be an affine left fibration with contractible `E`, and let `V` be a product of
finitely many copies of `W` with the space `T` at which all values come from `E`.  Arrows of sheaves
out of inverse images along `T ⟶ V`, each one pulled back from a counit over the base change of `p`
along one value, form a tuple of counits: the values are fixed one after the other.

## Main definitions and results

* `SatakeTheory.PulledCounit`: arrows pulled back from counits over a base change of `p`.
* `SatakeTheory.nonempty_pulledCounit`: counits over a space with one value are such arrows.
* `SatakeTheory.areCounits_of_pulledCounits`: such arrows at independent values are counits together.
-/

universe u

open CategoryTheory Functor SSet InfinityCat InfinityCat.Operators DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral
open Limits (Fan IsLimit)

noncomputable section

namespace SatakeTheory

/-- A tuple of counits, along an equal map. -/
theorem AreCounits.of_eq {E E' : Type*} [Category* E] [Category* E'] {P : E ⥤ FinPtd.{u}}
    {Q : E' ⥤ FinPtd.{u}} {hQ : IsOperatorCategory Q} {hP : IsOperatorCategory P} {n : ℕ}
    {z : Fin n → Colour Q} {z' : Fin n → Colour P} {R R' : OperatorMap Q P} (h : R' = R)
    {c : ∀ i, R.colour (z i) ⟶ z' i} (hc : AreCounits R hQ hP c) {c' : ∀ i, R'.colour (z i) ⟶ z' i}
    (hcc : ∀ i, c' i = eqToHom (congrArg (fun S : OperatorMap Q P => S.colour (z i)) h) ≫ c i) :
    AreCounits R' hQ hP c' := by
  subst h
  rwa [show c' = c from funext fun i => (hcc i).trans (Category.id_comp _)]

section

variable {C C' D D' E : Type*} [Category* C] [Category* C'] [Category* D] [Category* D']
  [Category* E] {F : C ⥤ D} {F₁ : C ⥤ E} {F₂ : E ⥤ D} (hF : F = F₁ ⋙ F₂) {M : C' ⥤ C}
  {G : C' ⥤ D'} {N : D' ⥤ D} {A : C} {B : D} {c : F.obj A ⟶ B} {x : C'} {y : D'} {α : A ≅ M.obj x}
  {β : B ≅ N.obj y} {θ : G.obj x ⟶ y} {e : F.obj (M.obj x) = N.obj (G.obj x)}
  (hc : c ≫ β.hom = F.map α.hom ≫ eqToHom e ≫ N.map θ)

include hF hc

/-- A pulled back arrow, over the first factor of a composite. -/
theorem pulledArrow_factor {M' : C' ⥤ E} (hM : M' = M ⋙ F₁) :
    (eqToHom (congr_obj hF A).symm ≫ c) ≫ β.hom =
      F₂.map ((F₁.mapIso α).hom ≫ eqToHom (congr_obj hM x).symm) ≫
        eqToHom (((congrArg F₂.obj (congr_obj hM x)).trans
          (congr_obj hF (M.obj x)).symm).trans e) ≫ N.map θ := by
  subst hF hM
  simp [hc]

/-- A pulled back arrow comes from one pulled back to the second factor of a composite. -/
theorem exists_pulledArrow_factor {N' : D' ⥤ E} (hN : N = N' ⋙ F₂)
    (e' : F₁.obj (M.obj x) = N'.obj (G.obj x)) : ∃ b : F₂.obj (N'.obj y) ⟶ B, IsIso b ∧
      c = eqToHom (congr_obj hF A) ≫ F₂.map (F₁.map α.hom ≫ eqToHom e' ≫ N'.map θ) ≫ b := by
  subst hF hN
  refine ⟨β.inv, inferInstance, (cancel_mono β.hom).1 ?_⟩
  simp [hc, eqToHom_map]

end

variable {k : Type u} [Field k] [CharZero k] {T T' U V V' W D E : Prestack k} {p : E ⟶ W}

/-- The inverse image of sheaves, as a map of categories of operators. -/
@[reducible] def pullbackOperators (φ : T ⟶ V) :=
  ofSymMon (isSymmetricMonoidalFunctor_pullback φ)

/-- **One affine map after the other.** -/
theorem areCounits_of_factor {t : T ⟶ U} {a : U ⟶ V} (ha : leftFibrations (Hom.points a))
    (haa : IsAffineMorphism (Hom.points a)) {s : T ⟶ V} (w : t ≫ a = s) {n : ℕ}
    {A : Fin n → sheafColours V} {B : Fin n → sheafColours T} {C : Fin n → sheafColours U}
    {c : ∀ i, (colourPullback s).obj (A i) ⟶ B i} {d : ∀ i, (colourPullback a).obj (A i) ⟶ C i}
    {b : ∀ i, (colourPullback t).obj (C i) ⟶ B i}
    (hc : ∀ i, c i = eqToHom (congr_obj (colourPullback_comp w) (A i)) ≫
      (colourPullback t).map (d i) ≫ b i) (i₀ : Fin n) (hd : ∀ i, i ≠ i₀ → IsIso (d i))
    (hd₀ : IsCounit (colourPullback a) (d i₀))
    (hb : AreCounits (pullbackOperators t) (isOperatorCategory_homotopyIndex _)
      (isOperatorCategory_homotopyIndex _) b) :
    AreCounits (pullbackOperators s) (isOperatorCategory_homotopyIndex _)
      (isOperatorCategory_homotopyIndex _) c := by
  have := quasicategory_dgAlgebra k
  obtain ⟨Γ, adj, hΓ⟩ := exists_affineProjection (isCoCartesianFamily_moduleFamilyProj k) a ha haa
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i₀.2; omega⟩
  have h := (areCounits_of_component adj hΓ d i₀ hd hd₀).comp hb
  refine h.of_eq (OperatorMap.ext' ((congrArg (fun f : _ ⟶ _ => (SSet.hoFunctor.map f).toFunctor)
      ((congrArg Prestack.pullback w.symm).trans (pullback_comp t a))).trans
        (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp _ _)))) hc

/-- An arrow of sheaves that is pulled back from a counit over a base change of `p`. -/
structure PulledCounit (p : E ⟶ W) (s : T ⟶ V) (v : V ⟶ W) {A : sheafColours V}
    {B : sheafColours T} (c : (colourPullback s).obj A ⟶ B) where
  /-- The base. -/
  base : Prestack k
  /-- The base change. -/
  total : Prestack k
  /-- Its projection. -/
  map : total ⟶ base
  /-- The map from the base. -/
  value : base ⟶ W
  /-- The map from the base change. -/
  lift : total ⟶ E
  isPullback : IsPullback (Hom.points lift) (Hom.points map) (Hom.points p) (Hom.points value)
  /-- The map to the base. -/
  toBase : V ⟶ base
  toBase_value : toBase ≫ value = v
  /-- The map to the base change. -/
  toTotal : T ⟶ total
  condition : toTotal ≫ map = s ≫ toBase
  /-- The sheaf on the base. -/
  source : sheafColours base
  /-- The sheaf on the base change. -/
  target : sheafColours total
  /-- The counit. -/
  counit : (colourPullback map).obj source ⟶ target
  isCounit : IsCounit (colourPullback map) counit
  /-- The source is an inverse image. -/
  sourceIso : A ≅ (colourPullback toBase).obj source
  /-- The target is an inverse image. -/
  targetIso : B ≅ (colourPullback toTotal).obj target
  comp_eq : c ≫ targetIso.hom = (colourPullback s).map sourceIso.hom ≫ pulledArrow condition counit

namespace PulledCounit

variable {s : T ⟶ V} {v : V ⟶ W} {A : sheafColours V} {B : sheafColours T}
  {c : (colourPullback s).obj A ⟶ B} (K : PulledCounit p s v c)

/-- The values at the source lie in `E`. -/
theorem comp_value : s ≫ v = (K.toTotal ≫ K.lift) ≫ p := by
  have h : K.lift ≫ p = K.map ≫ K.value :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext K.isPullback.w)
  refine (congrArg (s ≫ ·) K.toBase_value.symm).trans ?_
  rw [← Category.assoc, ← K.condition, Category.assoc, Category.assoc, h]

variable {t : T ⟶ U} {a : U ⟶ V} (w : t ≫ a = s)

/-- The arrow over a space between. -/
def factor : PulledCounit p t (a ≫ v) (A := (colourPullback a).obj A)
    (eqToHom (congr_obj (colourPullback_comp w) A).symm ≫ c) where
  __ := K
  toBase := a ≫ K.toBase
  toBase_value := by rw [Category.assoc, K.toBase_value]
  condition := by rw [← Category.assoc, w, K.condition]
  sourceIso := (colourPullback a).mapIso K.sourceIso ≪≫ eqToIso
    (congr_obj (colourPullback_comp rfl) K.source).symm
  comp_eq := pulledArrow_factor (colourPullback_comp w) K.comp_eq (colourPullback_comp rfl)

/-- **Fixing the value** gives a counit over the base change of `p`. -/
theorem exists_counit (hp : leftFibrations (Hom.points p)) (ha : IsAffineMorphism (Hom.points p))
    {e : U ⟶ E} (sq : IsPullback (Hom.points a) (Hom.points e) (Hom.points v) (Hom.points p))
    (he : t ≫ e = K.toTotal ≫ K.lift) :
    ∃ (C : sheafColours U) (d : (colourPullback a).obj A ⟶ C) (b : (colourPullback t).obj C ⟶ B),
      IsCounit (colourPullback a) d ∧ IsIso b ∧
        c = eqToHom (congr_obj (colourPullback_comp w) A) ≫ (colourPullback t).map d ≫ b := by
  have w₀ : a ≫ v = e ≫ p := ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq.w)
  obtain ⟨f, hf, hf'⟩ := exists_hom_of_isPullback K.isPullback e (a ≫ K.toBase)
    (by rw [Category.assoc, K.toBase_value, w₀])
  have := animatedAlgebras.quasicategory k
  have hm : leftFibrations (Hom.points K.map) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.{u + 1}.rlp) K.isPullback hp
  have hma : IsAffineMorphism (Hom.points K.map) :=
    ha.of_isPullback_over hp W.property
      (by rw [Hom.points_proj K.value]; exact K.base.property) K.isPullback
  have sq' : IsPullback (Hom.points f) (Hom.points a) (Hom.points K.map) (Hom.points K.toBase) := by
    refine IsPullback.of_right ?_ (congrArg Hom.points hf') K.isPullback
    rw [show Hom.points f ≫ Hom.points K.lift = Hom.points e from congrArg Hom.points hf,
      show Hom.points K.toBase ≫ Hom.points K.value = Hom.points v from
        congrArg Hom.points K.toBase_value]
    exact sq.flip
  have hn : t ≫ f = K.toTotal := by
    refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext (K.isPullback.hom_ext ?_ ?_))
    · exact congrArg Hom.points (((Category.assoc t f _).trans (congrArg (t ≫ ·) hf)).trans he)
    · exact congrArg Hom.points (((Category.assoc t f _).trans (congrArg (t ≫ ·) hf')).trans
        ((Category.assoc t a _).symm.trans ((congrArg (· ≫ K.toBase) w).trans K.condition.symm)))
  obtain ⟨b, hb, hcb⟩ := exists_pulledArrow_factor (colourPullback_comp w) K.comp_eq
    (colourPullback_comp hn) (colourPullback_obj_eq hf' K.source).symm
  exact ⟨_, _, b, (K.isCounit.baseChange hm hma hf' sq').map_comp K.sourceIso.hom, hb, hcb⟩

/-- **One arrow pulled back from a counit** and isomorphisms are counits together if the space with
a fixed value is equivalent to the source. -/
theorem areCounits {n : ℕ} {A : Fin n → sheafColours V} {B : Fin n → sheafColours T}
    {c : ∀ i, (colourPullback s).obj (A i) ⟶ B i} {i₀ : Fin n} (K : PulledCounit p s v (c i₀))
    (hc : ∀ i, i ≠ i₀ → IsIso (c i)) (hp : leftFibrations (Hom.points p))
    (ha : IsAffineMorphism (Hom.points p)) {e : U ⟶ E}
    (sq : IsPullback (Hom.points a) (Hom.points e) (Hom.points v) (Hom.points p)) {r : V ⟶ D}
    (hr : IsPointwiseEquivalence (a ≫ r)) (hs : IsPointwiseEquivalence (s ≫ r)) :
    AreCounits (pullbackOperators s) (isOperatorCategory_homotopyIndex _)
      (isOperatorCategory_homotopyIndex _) c := by
  obtain ⟨t, ht, hte⟩ := exists_hom_of_isPullback sq s _ K.comp_value
  have := animatedAlgebras.quasicategory k
  have hal : leftFibrations (Hom.points a) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.{u + 1}.rlp) sq.flip hp
  have haa : IsAffineMorphism (Hom.points a) :=
    ha.of_isPullback_over hp W.property (by rw [Hom.points_proj]; exact V.property) sq.flip
  have := Tori.isEquivalence_colourPullback (hr.of_comp_right (by rwa [← Category.assoc, ht]))
  have key : ∀ i, ∃ (C : sheafColours U) (d : (colourPullback a).obj (A i) ⟶ C)
      (b : (colourPullback t).obj C ⟶ B i),
        c i = eqToHom (congr_obj (colourPullback_comp ht) (A i)) ≫ (colourPullback t).map d ≫ b ∧
          (i ≠ i₀ → IsIso d) ∧ (i = i₀ → IsCounit (colourPullback a) d) ∧ IsIso b := fun i => by
    by_cases hi : i = i₀
    · subst hi
      obtain ⟨C, d, b, hd, hb, hcb⟩ := K.exists_counit ht hp ha sq hte
      exact ⟨C, d, b, hcb, fun h => absurd rfl h, fun _ => hd, hb⟩
    · have := hc i hi
      exact ⟨_, 𝟙 _, eqToHom (congr_obj (colourPullback_comp ht) (A i)).symm ≫ c i, by simp,
        fun _ => inferInstance, fun h => absurd h hi, inferInstance⟩
  choose C d b hcb hd hd₀ hb using key
  exact areCounits_of_factor hal haa ht hcb i₀ hd (hd₀ _ rfl) (areCounits_of_isIso b hb)

end PulledCounit

section

variable {s : T ⟶ V} {u : V ⟶ W} {x : sheafColours V} {y : sheafColours T}
  {θ : (colourPullback s).obj x ⟶ y} (hθ : IsCounit (colourPullback s) θ) {n : T' ⟶ T} {m : V' ⟶ V}
  {s' : T' ⟶ V'} (w : n ≫ s = s' ≫ m) {v : V' ⟶ W} (hv : m ≫ u = v)

include hθ hv

/-- A counit along an equivalence followed by a base change of `p` pulls back to such arrows. -/
theorem nonempty_pulledCounit_of_factor {Q : Prestack k} {t : T ⟶ Q}
    (ht : IsPointwiseEquivalence t) {a : Q ⟶ V} {b : Q ⟶ E}
    (sq : IsPullback (Hom.points b) (Hom.points a) (Hom.points p) (Hom.points u))
    (hta : t ≫ a = s) : Nonempty (PulledCounit p s' v (pulledArrow w θ)) := by
  have := Tori.isEquivalence_colourPullback ht
  obtain ⟨C, d, i, hd, hi⟩ := hθ.exists_of_comp (colourPullback_comp hta)
  exact ⟨{
    base := V
    total := Q
    map := a
    value := u
    lift := b
    isPullback := sq
    toBase := m
    toBase_value := hv
    toTotal := n ≫ t
    condition := by rw [Category.assoc, hta, w]
    source := x
    target := C
    counit := d
    isCounit := hd
    sourceIso := Iso.refl _
    targetIso := (colourPullback n).mapIso i ≪≫
      eqToIso (congr_obj (colourPullback_comp rfl) C).symm
    comp_eq := by
      have h := congrArg (colourPullback n).map hi
      rw [Functor.map_comp, Functor.map_comp, eqToHom_map] at h
      rw [pulledArrow, pulledArrow, Iso.trans_hom, Functor.mapIso_hom, Category.assoc,
        ← Category.assoc ((colourPullback n).map θ), h, congr_hom (colourPullback_comp rfl) d]
      simp }⟩

/-- **A counit over a space with a value** pulls back to such arrows. -/
theorem nonempty_pulledCounit (hp : leftFibrations (Hom.points p))
    (hE : IsPointwiseEquivalence (toPoint E)) {r : V ⟶ D} (hs : IsPointwiseEquivalence (s ≫ r))
    (hu : IsPointwiseEquivalence (prod.lift u r)) {z : T ⟶ E} (hz : s ≫ u = z ≫ p) :
    Nonempty (PulledCounit p s' v (pulledArrow w θ)) := by
  have sq : IsPullback (Hom.points (strictPullback.fst u p hp))
      (Hom.points (strictPullback.snd u p hp)) (Hom.points u) (Hom.points p) :=
    strictPullback.isPullback_points _ _ _
  obtain ⟨t, ht, -⟩ := exists_hom_of_isPullback sq s z hz
  exact nonempty_pulledCounit_of_factor hθ w hv
    ((isPointwiseEquivalence_of_isPullback hp hE hu sq).of_comp_right
      (by rwa [← Category.assoc, ht])) sq.flip ht

end

variable (hp : leftFibrations (Hom.points p)) (hE : IsPointwiseEquivalence (toPoint E))
include hp hE

/-- **Arrows pulled back from counits are counits together** over spaces with independent values in
`W`. -/
theorem areCounits_of_pulledCounits (ha : IsAffineMorphism (Hom.points p)) {n : ℕ} (J : Type)
    [Finite J] : ∀ {T V D P : Prestack k} {s : T ⟶ V} {r : V ⟶ D}
      (_ : IsPointwiseEquivalence (s ≫ r)) {q : J → (P ⟶ W)} (_ : IsLimit (Fan.mk P q)) {v : V ⟶ P}
      (_ : IsPointwiseEquivalence (prod.lift v r)) {A : Fin n → sheafColours V}
      {B : Fin n → sheafColours T} (c : ∀ i, (colourPullback s).obj (A i) ⟶ B i) (ι : J → Fin n)
      (_ : Function.Injective ι) (_ : ∀ i, (∀ j, ι j ≠ i) → IsIso (c i))
      (_ : ∀ j, PulledCounit p s (v ≫ q j) (c (ι j))),
      AreCounits (pullbackOperators s) (isOperatorCategory_homotopyIndex _)
        (isOperatorCategory_homotopyIndex _) c := by
  refine Finite.induction_empty_option (P := fun J => ∀ {T V D P : Prestack k} {s : T ⟶ V}
    {r : V ⟶ D} (_ : IsPointwiseEquivalence (s ≫ r)) {q : J → (P ⟶ W)} (_ : IsLimit (Fan.mk P q))
    {v : V ⟶ P} (_ : IsPointwiseEquivalence (prod.lift v r)) {A : Fin n → sheafColours V}
    {B : Fin n → sheafColours T} (c : ∀ i, (colourPullback s).obj (A i) ⟶ B i) (ι : J → Fin n)
    (_ : Function.Injective ι) (_ : ∀ i, (∀ j, ι j ≠ i) → IsIso (c i))
    (_ : ∀ j, PulledCounit p s (v ≫ q j) (c (ι j))),
    AreCounits (pullbackOperators s) (isOperatorCategory_homotopyIndex _)
      (isOperatorCategory_homotopyIndex _) c) ?_ ?_ ?_ J
  · intro J J' e ih T V D P s r hs q hq v hv A B c ι hι hc K
    exact ih hs (Fan.isLimitEquivOfEquiv e _ hq) hv c (ι ∘ e) (hι.comp e.injective)
      (fun i hi => hc i fun j hj => hi (e.symm j) (by simpa using hj)) fun j => K (e j)
  · intro T V D P s r hs q hq v hv A B c ι hι hc K
    have : IsIso (prod.snd P D) := ⟨prod.lift (Fan.IsLimit.lift hq fun j => nomatch j) (𝟙 D),
      prod.hom_ext (Fan.IsLimit.hom_ext hq _ _ fun j => nomatch j)
        (by rw [Category.assoc, prod.lift_snd, Category.comp_id, Category.id_comp]),
      prod.lift_snd _ _⟩
    have hr := hv.comp (isPointwiseEquivalence_of_isIso (prod.snd P D))
    rw [prod.lift_snd] at hr
    have := Tori.isEquivalence_colourPullback (hr.of_comp_right hs)
    exact areCounits_of_isIso c fun i => hc i fun j => nomatch j
  · intro J _ ih T V D P s r hs q hq v hv A B c ι hι hc K
    have := Tori.hasFiniteProducts_prestack k
    -- the first value is fixed
    let U := strictPullback (v ≫ q none) p hp
    let a : U ⟶ V := strictPullback.fst _ _ _
    let e : U ⟶ E := strictPullback.snd _ _ _
    have sq : IsPullback (Hom.points a) (Hom.points e) (Hom.points (v ≫ q none)) (Hom.points p) :=
      strictPullback.isPullback_points _ _ _
    obtain ⟨t, ht, hte⟩ := exists_hom_of_isPullback sq s _ (K none).comp_value
    have ha' : leftFibrations (Hom.points a) :=
      MorphismProperty.of_isPullback (P := leftHornInclusions.{u + 1}.rlp) sq.flip hp
    have := animatedAlgebras.quasicategory k
    have haa : IsAffineMorphism (Hom.points a) :=
      ha.of_isPullback_over hp W.property (by rw [Hom.points_proj]; exact V.property) sq.flip
    -- the others
    obtain ⟨m, hm, hmi⟩ := exists_isIso_option hq (Limits.productIsProduct fun _ : J => W)
    have hv' := hv.comp ((isPointwiseEquivalence_of_isIso (prod.lift (q none) m)).prodMap D)
    rw [show prod.lift v r ≫ prod.map (prod.lift (q none) m) (𝟙 D) =
      prod.lift (v ≫ prod.lift (q none) m) r from prod.hom_ext
        (by rw [Category.assoc, prod.map_fst, ← Category.assoc, prod.lift_fst, prod.lift_fst])
        (by rw [Category.assoc, prod.map_snd, Category.comp_id, prod.lift_snd, prod.lift_snd])]
      at hv'
    replace hv' := hv'.lift_assoc
    rw [Category.assoc, Category.assoc, prod.lift_fst, prod.lift_snd] at hv'
    replace hv' := isPointwiseEquivalence_of_isPullback hp hE hv' sq
    have key : ∀ i, ∃ (C : sheafColours U) (d : (colourPullback a).obj (A i) ⟶ C)
        (b : (colourPullback t).obj C ⟶ B i), (c i =
          eqToHom (congr_obj (colourPullback_comp ht) (A i)) ≫
            (colourPullback t).map d ≫ b) ∧ (i ≠ ι none → IsIso d) ∧
          (i = ι none → IsCounit (colourPullback a) d) ∧ ((∀ j, ι (some j) ≠ i) → IsIso b) ∧
          ∀ j, ι (some j) = i → Nonempty (PulledCounit p t (a ≫ v ≫ q (some j)) b) := fun i => by
      by_cases hi : i = ι none
      · subst hi
        obtain ⟨C, d, b, hd, hb, hcb⟩ := (K none).exists_counit ht hp ha sq hte
        exact ⟨C, d, b, hcb, fun h => absurd rfl h, fun _ => hd, fun _ => hb,
          fun j hj => nomatch hι hj⟩
      · refine ⟨_, 𝟙 _, eqToHom (congr_obj (colourPullback_comp ht) (A i)).symm ≫ c i, by simp,
          fun _ => inferInstance, fun h => absurd h hi, fun h => ?_, ?_⟩
        · have := hc i fun j => match j with
            | none => Ne.symm hi
            | some j => h j
          infer_instance
        · rintro j rfl
          exact ⟨(K (some j)).factor ht⟩
    choose C d b hcb hd hd₀ hb hK using key
    refine areCounits_of_factor ha' haa ht hcb (ι none) hd (hd₀ _ rfl) ?_
    refine ih (r := a ≫ r) ?_ (Limits.productIsProduct fun _ : J => W) (v := a ≫ v ≫ m) ?_ b
      (ι ∘ some) (hι.comp (Option.some_injective _)) hb fun j => ?_
    · rwa [← Category.assoc, ht]
    · convert hv' using 1
      exact prod.hom_ext
        (by rw [Category.assoc, prod.lift_fst, prod.lift_fst])
        (by rw [Category.assoc, prod.lift_snd, prod.lift_snd])
    · refine cast (congrArg (fun x => PulledCounit p t x (b (ι (some j)))) ?_) (hK _ j rfl).some
      rw [Category.assoc, Category.assoc]
      exact congrArg (fun x => a ≫ v ≫ x) (hm j).symm

end SatakeTheory

end
