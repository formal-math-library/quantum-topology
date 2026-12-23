import Canon.Lemmas.SatakeTheory.Existence.Strata.Restrictions
import Canon.Lemmas.SatakeTheory.Existence.Strata.Vanishing
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Pi.Basic

/-!
# Strata of tuples of colours from those of single colours

Let a triangulated category be given over each tuple of colours of the factorisation operad, with
transports.  It has strata as soon as the category over a tuple is the product of those over its
colours, transport to a diagonal of one colour has a fully faithful left adjoint, whose values
vanish off the diagonal, transport to the locus where all labels are disjoint has a fully faithful
right adjoint, and objects are detected on the loci where any two labels agree or are disjoint.

## Main definitions and results

* `SatakeTheory.HasColourStrata`: the hypotheses.
* `SatakeTheory.HasColourStrata.stratification`: the strata.
-/

universe v v' u u' w

open CategoryTheory Limits Pretriangulated InfinityCat LanglandsStatement ZeroObject

namespace SatakeTheory

section Product

variable {C : Type u} [Category.{v} C] {ι : Type*} {D : ι → Type u'} [∀ i, Category.{v'} (D i)]
  [∀ i, HasZeroObject (D i)] {G : ∀ i, C ⥤ D i}

/-- **The projections of a product** have fully faithful left adjoints, whose values vanish at the
other factors. -/
theorem exists_leftAdjoint_of_pi' (hG : (Functor.pi' G).IsEquivalence) (a : ι) :
    ∃ (L : D a ⥤ C) (adj : L ⊣ G a), IsIso adj.unit ∧
      ∀ b, b ≠ a → ∀ B, IsZero ((G b).obj (L.obj B)) := by
  classical
  let E := Functor.pi' G
  let z : D a → ∀ i, D i := Function.update (fun i => 0) a
  let ε : ∀ B i, (G i).obj (E.objPreimage (z B)) ≅ z B i := fun B i =>
    Pi.isoApp (E.objObjPreimageIso (z B)) i
  have hb : ∀ B b, b ≠ a → IsZero ((G b).obj (E.objPreimage (z B))) := fun B b h =>
    (isZero_zero (D b)).of_iso (ε B b ≪≫ eqToIso (Function.update_of_ne h _ _))
  let η : ∀ B, B ≅ (G a).obj (E.objPreimage (z B)) := fun B =>
    (ε B a ≪≫ eqToIso (Function.update_self _ _ _)).symm
  have hbij : ∀ B A, Function.Bijective
      fun n : E.objPreimage (z B) ⟶ A => (η B).hom ≫ (G a).map n := by
    refine fun B A => ⟨fun n n' h => E.map_injective (funext fun b => ?_), fun φ => ?_⟩
    · by_cases hba : b = a
      · subst hba
        exact (cancel_epi (η B).hom).1 h
      · exact (hb B b hba).eq_of_src _ _
    · refine ⟨E.preimage (Function.update (fun b => (isZero_zero (D b)).from_ _ ≫
        (isZero_zero (D b)).to_ _) a ((η B).inv ≫ φ)), ?_⟩
      exact (congrArg ((η B).hom ≫ ·) ((congrFun (E.map_preimage _) a).trans
        (Function.update_self _ _ _))).trans ((η B).hom_inv_id_assoc φ)
  let e : ∀ B A, (E.objPreimage (z B) ⟶ A) ≃ (B ⟶ (G a).obj A) := fun B A =>
    Equiv.ofBijective _ (hbij B A)
  have he : ∀ B A A' (g : A ⟶ A') (h : E.objPreimage (z B) ⟶ A),
      e B A' (h ≫ g) = e B A h ≫ (G a).map g := fun B A A' g h => by simp [e]
  refine ⟨Adjunction.leftAdjointOfEquiv e he, Adjunction.adjunctionOfEquivLeft e he, ?_,
    fun b hba B => hb B b hba⟩
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun B => ?_
  have : (Adjunction.adjunctionOfEquivLeft e he).unit.app B = (η B).hom := by
    simp [Adjunction.adjunctionOfEquivLeft, e]
  rw [this]
  infer_instance

/-- A product of functors that agree up to equivalences with those of an equivalence is one. -/
theorem isEquivalence_pi'_of_iso {I : Type*} {C : Type*} [Category* C] {D E E' : I → Type*}
    [∀ i, Category* (D i)] [∀ i, Category* (E i)] [∀ i, Category* (E' i)] {T : ∀ i, C ⥤ D i}
    {G : ∀ i, D i ⥤ E i} {V : ∀ i, C ⥤ E' i} {K : ∀ i, E' i ⥤ E i}
    (hG : ∀ i, (G i).IsEquivalence) (hK : ∀ i, (K i).IsEquivalence)
    (hV : (Functor.pi' V).IsEquivalence) (e : ∀ i, Nonempty (T i ⋙ G i ≅ V i ⋙ K i)) :
    (Functor.pi' T).IsEquivalence := by
  have : (Functor.pi' T ⋙ Functor.pi G).IsEquivalence :=
    Functor.isEquivalence_of_iso (F := Functor.pi' V ⋙ Functor.pi K)
      (NatIso.ofComponents (fun A => Pi.isoMk fun i => ((e i).some.app A).symm) fun {A B} φ =>
        funext fun i => (e i).some.inv.naturality φ)
  exact Functor.isEquivalence_of_comp_right _ (Functor.pi G)
end Product

/-- The partition that joins two labels. -/
def pairSetoid {α : Type*} (i j : α) : Setoid α where
  r x y := x = y ∨ (x = i ∨ x = j) ∧ (y = i ∨ y = j)
  iseqv := ⟨fun _ => .inl rfl, fun h => h.imp Eq.symm And.symm, fun {x y z} h h' => by
    rcases h with rfl | h
    · exact h'
    · rcases h' with rfl | h'
      · exact .inr h
      · exact .inr ⟨h.1, h'.2⟩⟩

/-- It is the smallest one in which they are in one class. -/
theorem pairSetoid_le {α : Type*} {i j : α} {R : Setoid α} : pairSetoid i j ≤ R ↔ R i j := by
  refine ⟨fun h => h (.inr ⟨.inl rfl, .inr rfl⟩), fun h {x y} hxy => ?_⟩
  rcases hxy with rfl | ⟨rfl | rfl, rfl | rfl⟩
  exacts [R.refl _, R.refl _, h, R.symm h, R.refl _]

variable {𝒯 : FactorisationOperad.{w} → Type u'} [∀ X, Category.{v'} (𝒯 X)]
  [∀ X, HasZeroObject (𝒯 X)] [∀ X, HasShift (𝒯 X) ℤ] [∀ X, Preadditive (𝒯 X)]
  [∀ X (n : ℤ), (shiftFunctor (𝒯 X) n).Additive] [∀ X, Pretriangulated (𝒯 X)]

/-- Transports of triangulated categories over the tuples of colours that have strata over single
colours. -/
structure HasColourStrata
    (T : ∀ {X Y : FactorisationOperad.{w}}, (X ⟶ Y) → 𝒯 X ⥤ 𝒯 Y) : Prop where
  nonempty_comp {X Y Z : FactorisationOperad.{w}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Nonempty (T f ⋙ T g ≅ T (f ≫ g))
  isExact {X Y : FactorisationOperad.{w}} {f : X ⟶ Y} (hf : IsUnaryMap f) : IsExactFunctor (T f)
  /-- The category over a tuple is the product of those over its colours. -/
  isEquivalence_pi' {X : FactorisationOperad.{w}} {Y : Fin X.index.card → FactorisationOperad.{w}}
    {f : ∀ a, X ⟶ Y a} (hf : ∀ a, RestrictsTo (f a) a ⊥ (X.colour a).cluster) :
    (Functor.pi' fun a => T (f a)).IsEquivalence
  /-- Objects supported on the diagonal of two labels. -/
  exists_leftAdjoint {X Y : FactorisationOperad.{w}} {a : Fin X.index.card} (ha : ∀ a', a' = a)
    {i j : (X.colour a).Label} (hij : (X.colour a).cluster i j) (hne : i ≠ j) {f : X ⟶ Y}
    (hf : RestrictsTo f a (pairSetoid i j) (X.colour a).cluster) :
    ∃ (L : 𝒯 Y ⥤ 𝒯 X) (adj : L ⊣ T f), IsIso adj.unit ∧
      ∀ {U : FactorisationOperad.{w}} {r : X ⟶ U} {R C : Setoid (X.colour a).Label},
        RestrictsTo r a R C → ¬ C i j → ∀ B, IsZero ((T r).obj (L.obj B))
  /-- Objects extended from the locus where all labels are disjoint. -/
  exists_rightAdjoint {X Y : FactorisationOperad.{w}} {a : Fin X.index.card} (ha : ∀ a', a' = a)
    {f : X ⟶ Y} (hf : RestrictsTo f a ⊥ ⊥) : ∃ (R : 𝒯 Y ⥤ 𝒯 X) (adj : T f ⊣ R), IsIso adj.counit
  /-- Detection on strata. -/
  isZero {X : FactorisationOperad.{w}} {a : Fin X.index.card} (ha : ∀ a', a' = a) {A : 𝒯 X}
    (hA : ∀ {U : FactorisationOperad.{w}} {r : X ⟶ U} {R : Setoid (X.colour a).Label},
      RestrictsTo r a R R → IsZero ((T r).obj A)) : IsZero A

namespace HasColourStrata

variable {T : ∀ {X Y : FactorisationOperad.{w}}, (X ⟶ Y) → 𝒯 X ⥤ 𝒯 Y} (h : HasColourStrata T)
  {X Y U : FactorisationOperad.{w}}

include h

/-- **Morphisms to an object without values on the diagonals** are those over the locus where all
labels are disjoint. -/
theorem bijective_map {a : Fin X.index.card} (ha : ∀ a', a' = a) {o : X ⟶ U}
    (ho : RestrictsTo o a ⊥ ⊥) {G : 𝒯 X}
    (hG : ∀ {Y : FactorisationOperad.{w}} {f : X ⟶ Y} {i j : (X.colour a).Label},
      (X.colour a).cluster i j → i ≠ j → RestrictsTo f a (pairSetoid i j) (X.colour a).cluster →
        IsZero ((T f).obj G)) (A : 𝒯 X) :
    Function.Bijective ((T o).map : (A ⟶ G) → ((T o).obj A ⟶ (T o).obj G)) := by
  obtain ⟨J, adj, hc⟩ := h.exists_rightAdjoint ha ho
  let η : G ⟶ J.obj ((T o).obj G) := adj.unit.app G
  have hηc : (T o).map η ≫ adj.counit.app ((T o).obj G) = 𝟙 ((T o).obj G) :=
    adj.left_triangle_components G
  have hη : IsIso η := by
    obtain ⟨C, g, δ, hC⟩ := distinguished_cocone_triangle η
    refine (Triangle.isZero₃_iff_isIso₁ _ hC).1 (h.isZero ha fun {V r R} hr => ?_)
    by_cases hR : R = ⊥
    · subst hR
      obtain ⟨r', hr', rfl⟩ := ho.exists_factor hr le_rfl le_rfl
      obtain ⟨e⟩ := h.nonempty_comp o r'
      obtain ⟨δ', h'⟩ := h.isExact ho.toIsUnaryMap _ hC
      have : IsIso ((T o).map η) := IsIso.of_isIso_fac_right hηc
      exact ((h.isExact hr').isZero (Triangle.isZero₃_of_isIso₁ _ h' this)).of_iso (e.app C).symm
    · obtain ⟨i, j, hij, hne⟩ : ∃ i j, R i j ∧ i ≠ j := by
        by_contra hn
        push Not at hn
        exact hR (le_bot_iff.1 fun {i j} hij => hn i j hij)
      obtain ⟨t, hta, ht, hR', hC'⟩ := hr.exists_label
      have hle : R ≤ (X.colour a).cluster := fun {i j} hij =>
        r.reflects a t hta i j ((hC' i j).2 hij)
      obtain ⟨Y, f, hf⟩ := exists_restrictsTo X a (pairSetoid_le.2 (hle hij)) le_rfl
      obtain ⟨r', hr', rfl⟩ := hf.exists_factor hr (pairSetoid_le.2 hij) hle
      obtain ⟨e⟩ := h.nonempty_comp f r'
      obtain ⟨δ', h'⟩ := h.isExact hf.toIsUnaryMap _ hC
      obtain ⟨L, adj', -, hL⟩ := h.exists_leftAdjoint ha (hle hij) hne hf
      have hz : IsZero ((T f).obj (J.obj ((T o).obj G))) := by
        rw [IsZero.iff_id_eq_zero]
        apply (adj'.homEquiv _ _).symm.injective
        apply (adj.homEquiv _ _).symm.injective
        exact (hL ho (fun h => hne h) _).eq_of_src _ _
      exact ((h.isExact hr').isZero (Triangle.isZero₃_of_isIso₁ _ h'
        ((hG (hle hij) hne hf).isIso hz _))).of_iso (e.app C).symm
  have key : (fun φ : A ⟶ G => adj.homEquiv A _ ((T o).map φ)) = fun φ => φ ≫ η :=
    funext fun φ => by simp [adj.homEquiv_unit, η]
  refine ((adj.homEquiv A ((T o).obj G)).comp_bijective _).1 ?_
  refine (congrArg Function.Bijective key).mpr ⟨fun φ ψ hφ => (cancel_mono _).1 hφ, fun φ =>
    ⟨φ ≫ inv η, by simp⟩⟩

omit h in
/-- The projection to a colour, with the colour that is left. -/
theorem exists_position (X : FactorisationOperad.{w}) (a : Fin X.index.card) :
    ∃ (Y : FactorisationOperad.{w}) (f : X ⟶ Y) (s : Fin Y.index.card) (hs : f.index a = some s),
      RestrictsTo f a ⊥ (X.colour a).cluster ∧ (∀ s', s' = s) ∧
        Function.Injective (f.label a s hs) ∧ ∀ i j, (Y.colour s).cluster (f.label a s hs i)
          (f.label a s hs j) ↔ (X.colour a).cluster i j := by
  obtain ⟨Y, f, hf⟩ := exists_restrictsTo X a (bot_le (a := (X.colour a).cluster)) le_rfl
  obtain ⟨s, hs, hsu, hR, hC⟩ := hf.exists_label
  exact ⟨Y, f, s, hs, hf, hsu, fun i j hij => (hR i j).1 hij, hC⟩

omit h in
/-- The partition that joins the images of two labels. -/
theorem pairSetoid_map {α β : Type*} {f : α → β} (hf : Function.Injective f) {i j x y : α} :
    pairSetoid (f i) (f j) (f x) (f y) ↔ pairSetoid i j x y := by
  change f x = f y ∨ (f x = f i ∨ f x = f j) ∧ (f y = f i ∨ f y = f j) ↔ _
  simp only [hf.eq_iff]
  rfl

/-- **Objects supported on the diagonal of two labels of a colour.** -/
theorem exists_leftAdjoint_tuple {a : Fin X.index.card} {i j : (X.colour a).Label}
    (hij : (X.colour a).cluster i j) (hne : i ≠ j) {f : X ⟶ Y}
    (hf : RestrictsTo f a (pairSetoid i j) (X.colour a).cluster) :
    ∃ (L : 𝒯 Y ⥤ 𝒯 X) (adj : L ⊣ T f), IsIso adj.unit ∧
      ∀ {U : FactorisationOperad.{w}} (r : X ⟶ U), IsUnaryMap r → (∃ c, IsSeparateAt U c) →
        (∃ r' : Y ⟶ U, IsUnaryMap r' ∧ f ≫ r' = r) ∨ ∀ B, IsZero ((T r).obj (L.obj B)) := by
  choose P p s hs hp hsu hinj hC using exists_position X
  obtain ⟨f', hf', rfl⟩ := (hp a).exists_factor hf bot_le le_rfl
  have hf'' : RestrictsTo f' (s a) (pairSetoid ((p a).label a (s a) (hs a) i)
      ((p a).label a (s a) (hs a) j)) ((P a).colour (s a)).cluster :=
    (hp a).of_comp hf' hf (hs a) (fun _ _ => pairSetoid_map (hinj a)) (hC a)
  obtain ⟨L, adj, hu, hL⟩ := h.exists_leftAdjoint (hsu a) ((hC a i j).2 hij)
    (fun e => hne (hinj a e)) hf''
  obtain ⟨L', adj', hu', hL'⟩ := exists_leftAdjoint_of_pi' (h.isEquivalence_pi' hp) a
  obtain ⟨e⟩ := h.nonempty_comp (p a) f'
  have h₁ := adj.fullyFaithfulLOfIsIsoUnit
  have h₂ := adj'.fullyFaithfulLOfIsIsoUnit
  have := (h₁.comp h₂).full
  have := (h₁.comp h₂).faithful
  refine ⟨L ⋙ L', (adj.comp adj').ofNatIsoRight e, inferInstance, fun {U} r hr hU => ?_⟩
  obtain ⟨c, hc, hcl⟩ := hU
  obtain ⟨b, R, C, hrR, hRC, hC'⟩ := hr.exists_restrictsTo hc
  obtain ⟨r', hr', rfl⟩ := (hp b).exists_factor hrR bot_le hC'
  obtain ⟨e'⟩ := h.nonempty_comp (p b) r'
  by_cases hb : b = a
  · subst hb
    by_cases hijR : R i j
    · exact .inl (hf.exists_factor hrR (pairSetoid_le.2 hijR) hC')
    · obtain ⟨t, hbt, -, hR, -⟩ := hrR.exists_label
      obtain ⟨s', D, D', hD, -, -⟩ := hr'.exists_restrictsTo hc
      obtain rfl := hsu b s'
      obtain ⟨t', hst, -, -, hDC⟩ := hD.exists_label
      obtain rfl := hc t'
      have hl := FactorisationOperad.Hom.comp_label (p b) r' (hs b) hst
      have hD' : ¬ D' ((p b).label b (s b) (hs b) i) ((p b).label b (s b) (hs b) j) := fun h => by
        have h' := (hDC _ _).2 h
        rw [hcl] at h'
        obtain rfl := Option.some_injective _ (hbt.symm.trans
          (FactorisationOperad.comp_eq_some (hs b) hst))
        exact hijR ((hR i j).1 ((hl i).trans (Eq.trans h' (hl j).symm)))
      exact .inr fun B => (hL hD hD' B).of_iso ((e'.app _).symm ≪≫ (T r').mapIso
        ((asIso adj'.unit).app (L.obj B)).symm)
  · exact .inr fun B => ((h.isExact hr').isZero (hL' b hb _)).of_iso (e'.app _).symm

/-- **Morphisms to an object without values on the diagonals**, over all colours of a tuple. -/
theorem bijective_map_tuple {G : 𝒯 X}
    (hG : ∀ {Y : FactorisationOperad.{w}} {f : X ⟶ Y} {a : Fin X.index.card}
      {i j : (X.colour a).Label}, (X.colour a).cluster i j → i ≠ j →
        RestrictsTo f a (pairSetoid i j) (X.colour a).cluster → IsZero ((T f).obj G))
    {V : Fin X.index.card → FactorisationOperad.{w}} {o : ∀ a, X ⟶ V a}
    (ho : ∀ a, RestrictsTo (o a) a ⊥ ⊥) (A : 𝒯 X) :
    Function.Bijective fun (φ : A ⟶ G) a => (T (o a)).map φ := by
  choose P p s hs hp hsu hinj hC using exists_position X
  choose o' ho' hpo using fun a => (hp a).exists_factor (ho a) le_rfl bot_le
  have hbij : ∀ a, Function.Bijective ((T (o' a)).map :
      ((T (p a)).obj A ⟶ (T (p a)).obj G) → ((T (o' a)).obj _ ⟶ (T (o' a)).obj _)) := fun a => by
    have ho'' : RestrictsTo (o' a) (s a) ⊥ ⊥ := (hp a).of_comp (ho' a) (by rw [hpo a]; exact ho a)
      (hs a) (fun i j => (hinj a).eq_iff) fun i j => (hinj a).eq_iff
    refine h.bijective_map (hsu a) ho'' (fun {Y f i j} hij hne hf => ?_) _
    obtain ⟨i, rfl⟩ := (hp a).surjective a _ (hs a) i
    obtain ⟨j, rfl⟩ := (hp a).surjective a _ (hs a) j
    obtain ⟨e⟩ := h.nonempty_comp (p a) f
    exact (hG ((hC a i j).1 hij) (fun e => hne (congrArg _ e)) ((hp a).comp (hs a) hf
      (fun _ _ => pairSetoid_map (hinj a)) (hC a))).of_iso (e.app G)
  have hE : Function.Bijective fun (φ : A ⟶ G) a => (T (p a)).map φ := by
    have := h.isEquivalence_pi' hp
    exact (Functor.FullyFaithful.ofFullyFaithful (Functor.pi' fun a => T (p a))).map_bijective A G
  let e : ∀ a, T (p a) ⋙ T (o' a) ≅ T (o a) := fun a =>
    (hpo a ▸ h.nonempty_comp (p a) (o' a) : Nonempty (T (p a) ⋙ T (o' a) ≅ T (o a))).some
  have hn : ∀ a (φ : A ⟶ G), (T (o' a)).map ((T (p a)).map φ) ≫ (e a).hom.app G =
      (e a).hom.app A ≫ (T (o a)).map φ := fun a φ => (e a).hom.naturality φ
  refine ⟨fun φ ψ hφ => hE.1 (funext fun a => (hbij a).1 ((cancel_mono ((e a).hom.app G)).1 ?_)),
    fun ψ => ?_⟩
  · rw [hn, hn, show (T (o a)).map φ = (T (o a)).map ψ from congrFun hφ a]
  · choose χ hχ using fun a => (hbij a).2 ((e a).hom.app A ≫ ψ a ≫ (e a).inv.app G)
    obtain ⟨φ, hφ⟩ := hE.2 χ
    refine ⟨φ, funext fun a => (cancel_epi ((e a).hom.app A)).1 ?_⟩
    rw [← hn, show (T (p a)).map φ = χ a from congrFun hφ a, hχ]
    simp

end HasColourStrata

/-- **The diagonals of the colours of a tuple**, in a list. -/
theorem exists_diagonals (X : FactorisationOperad.{w}) : ∃ l : List (Σ Y, X ⟶ Y),
    (∀ e ∈ l, ∃ (a : Fin X.index.card) (i j : (X.colour a).Label), (X.colour a).cluster i j ∧
      i ≠ j ∧ RestrictsTo e.2 a (pairSetoid i j) (X.colour a).cluster) ∧
    ∀ (a : Fin X.index.card) (i j : (X.colour a).Label), (X.colour a).cluster i j → i ≠ j →
      ∃ e ∈ l, RestrictsTo e.2 a (pairSetoid i j) (X.colour a).cluster := by
  classical
  choose Y f hf using fun q : {q : Σ a, (X.colour a).Label × (X.colour a).Label //
    (X.colour q.1).cluster q.2.1 q.2.2} =>
      exists_restrictsTo X q.1.1 (pairSetoid_le.2 q.2) le_rfl
  refine ⟨((Finset.univ.filter fun q : {q : Σ a, (X.colour a).Label × (X.colour a).Label //
    (X.colour q.1).cluster q.2.1 q.2.2} => q.1.2.1 ≠ q.1.2.2).toList.map fun q => ⟨Y q, f q⟩),
      fun e he => ?_, fun a i j hij hne => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 he
    exact ⟨q.1.1, q.1.2.1, q.1.2.2, q.2, (Finset.mem_filter.1 (Finset.mem_toList.1 hq)).2, hf q⟩
  · exact ⟨_, List.mem_map.2 ⟨⟨⟨a, i, j⟩, hij⟩, Finset.mem_toList.2 (Finset.mem_filter.2
      ⟨Finset.mem_univ _, hne⟩), rfl⟩, hf ⟨⟨a, i, j⟩, hij⟩⟩

/-- The number of labels of a tuple. -/
def numLabels (X : FactorisationOperad.{w}) : ℕ :=
  ∑ a, ((X.colour a).size + 1)

/-- A diagonal has fewer labels. -/
theorem RestrictsTo.numLabels_lt {X Y : FactorisationOperad.{w}} {f : X ⟶ Y}
    {a : Fin X.index.card} {i j : (X.colour a).Label} {C : Setoid (X.colour a).Label} (hne : i ≠ j)
    (hf : RestrictsTo f a (pairSetoid i j) C) : numLabels Y < numLabels X := by
  obtain ⟨s, hs, hsu, hR, -⟩ := hf.exists_label
  have h₁ : numLabels Y = (Y.colour s).size + 1 :=
    Finset.sum_eq_single_of_mem s (Finset.mem_univ s) fun b _ hb => (hb (hsu b)).elim
  have h₂ := Fintype.card_lt_of_surjective_not_injective _ (hf.surjective a s hs) fun h =>
    hne (h ((hR i j).2 (pairSetoid_le.1 le_rfl)))
  rw [Fintype.card_fin, Fintype.card_fin] at h₂
  rw [h₁]
  exact h₂.trans_le (Finset.single_le_sum (f := fun a => (X.colour a).size + 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))

/-- **The strata of tuples of colours.** -/
noncomputable def HasColourStrata.stratification
    {T : ∀ {X Y : FactorisationOperad.{w}}, (X ⟶ Y) → 𝒯 X ⥤ 𝒯 Y} (h : HasColourStrata T) :
    Stratification 𝒯 where
  transport := T
  nonempty_comp := h.nonempty_comp
  restriction := fun _ _ f => IsUnaryMap f
  comp_mem _ _ hf hg := hf.comp hg
  isExact _ hf := h.isExact hf
  IsStratum U := ∃ c, IsSeparateAt U c
  closed X := (exists_diagonals X).choose
  size := numLabels
  size_lt e he := by
    obtain ⟨a, i, j, -, hne, hf⟩ := (exists_diagonals _).choose_spec.1 e he
    exact hf.numLabels_lt hne
  restriction_closed e he := by
    obtain ⟨a, i, j, -, -, hf⟩ := (exists_diagonals _).choose_spec.1 e he
    exact hf.toIsUnaryMap
  Part X := Fin X.index.card
  openPart {X} a := (exists_restrictsTo X a le_rfl bot_le).choose
  toOpen {X} a := (exists_restrictsTo X a le_rfl bot_le).choose_spec.choose
  restriction_toOpen {X} a := (exists_restrictsTo X a le_rfl bot_le).choose_spec.choose_spec.1
  isStratum_openPart {X} a := by
    have hf := (exists_restrictsTo X a le_rfl bot_le).choose_spec.choose_spec
    obtain ⟨s, hs, hsu, -, hC⟩ := hf.exists_label
    refine ⟨s, hsu, le_bot_iff.1 fun {i j} hij => ?_⟩
    obtain ⟨i, rfl⟩ := hf.surjective a s hs i
    obtain ⟨j, rfl⟩ := hf.surjective a s hs j
    exact congrArg _ ((hC i j).1 hij)
  exists_leftAdjoint e he := by
    obtain ⟨a, i, j, hij, hne, hf⟩ := (exists_diagonals _).choose_spec.1 e he
    exact h.exists_leftAdjoint_tuple hij hne hf
  bijective_toOpen {X} G hG := h.bijective_map_tuple (fun {Y f a i j} hij hne hf => by
    obtain ⟨e, he, hf'⟩ := (exists_diagonals _).choose_spec.2 a i j hij hne
    obtain ⟨r, hr, rfl⟩ := hf'.exists_factor hf le_rfl le_rfl
    obtain ⟨i⟩ := h.nonempty_comp e.2 r
    exact ((h.isExact hr).isZero (hG e he)).of_iso (i.app G).symm)
      fun a => (exists_restrictsTo X a le_rfl bot_le).choose_spec.choose_spec

/-- **A restriction to a stratum** lies on a diagonal or keeps all labels of a colour apart. -/
theorem HasColourStrata.closed_or_restrictsTo
    {T : ∀ {X Y : FactorisationOperad.{w}}, (X ⟶ Y) → 𝒯 X ⥤ 𝒯 Y} (h : HasColourStrata T)
    {X U : FactorisationOperad.{w}} {r : X ⟶ U} (hr : IsUnaryMap r) (hU : ∃ c, IsSeparateAt U c) :
    (∃ e ∈ h.stratification.closed X, ∃ r' : e.1 ⟶ U, IsUnaryMap r' ∧ e.2 ≫ r' = r) ∨
      ∃ a, RestrictsTo r a ⊥ ⊥ := by
  obtain ⟨c, hc, hcl⟩ := hU
  obtain ⟨a, R, C, hrR, hRC, hC⟩ := hr.exists_restrictsTo hc
  have hCR : C ≤ R := fun {i j} hij => by
    obtain ⟨t, hat, -, hR, hC'⟩ := hrR.exists_label
    obtain rfl := hc t
    have h' := (hC' i j).2 hij
    rw [hcl] at h'
    exact (hR i j).1 h'
  by_cases hR : R = ⊥
  · subst hR
    obtain rfl := le_bot_iff.1 hCR
    exact .inr ⟨a, hrR⟩
  · obtain ⟨i, j, hij, hne⟩ : ∃ i j, R i j ∧ i ≠ j := by
      by_contra hn
      push Not at hn
      exact hR (le_bot_iff.1 fun {i j} hij => hn i j hij)
    obtain ⟨e, he, hf⟩ := (exists_diagonals X).choose_spec.2 a i j (hC (hRC hij)) hne
    exact .inl ⟨e, he, hf.exists_factor hrR (pairSetoid_le.2 hij) hC⟩

end SatakeTheory
