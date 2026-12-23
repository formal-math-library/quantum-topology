import Canon.Lemmas.MainEquivalence.DegreeParts.SymmetricObjects

/-!
# Arrows out of an object that is a sum on strata

Let groups act on objects `c i`, and let `b` receive invariant arrows from their images, such that
on strata that detect isomorphisms `b` is the sum of the `c i`, up to the action.  Then the arrows
out of `b` are families of invariant arrows out of the `c i`.

Original citation: Mac Lane, Categories for the Working Mathematician.
See more: Adámek, Herrlich and Strecker, Abstract and Concrete Categories: The Joy of Cats,
Definition 8.30.

## Main results

* `ActedObject.exists_restrictArrow_act`: the action exchanges the restrictions to a stratum.
* `SatakeTheory.MainEquivalence.exists_equiv_of_strata`: arrows out of a sum on strata.
-/

open CategoryTheory Limits

namespace SatakeTheory.MainEquivalence

section

variable {A C V : Type*} [Category* A] [Category* C] [Category* V] {H : Type*} [Group H]
  {P : H → C ⥤ C} {hP : ∀ σ τ, P τ ⋙ P σ = P (σ * τ)} (c : ActedObject P hP)

/-- The action compares the restrictions of an arrow along functors that the group exchanges. -/
theorem ActedObject.exists_restrictArrow_act {s : A ⥤ C} (hs : ∀ σ, s ⋙ P σ = s) (σ : H)
    {S S' : C ⥤ V} (h : P σ ⋙ S = S') {j : A ⥤ V} (h₁ : s ⋙ S = j) (h₂ : s ⋙ S' = j) :
    ∃ t : S.obj c.obj ⟶ S'.obj c.obj, IsIso t ∧ ∀ (X : A) (x : c.obj ⟶ s.obj X),
      restrictArrow S h₁ ((c.onArrows hs).act σ x) = t ≫ restrictArrow S' h₂ x := by
  refine ⟨S.map (c.move σ).hom ≫ eqToHom (Functor.congr_obj h c.obj), inferInstance, fun X x => ?_⟩
  have := restrictArrow_restrictArrow (hs σ) h₁ h h₂ x
  simp only [restrictArrow, ActedObject.onArrows, Functor.map_comp, Category.assoc] at this ⊢
  rw [this]

end

variable {A D I : Type*} [Category* A] [Category* D] {B C : I → Type*} [∀ i, Category* (B i)]
  [∀ i, Category* (C i)] {H : I → Type*} [∀ i, Group (H i)] {P : ∀ i, H i → C i ⥤ C i}
  {hP : ∀ i σ τ, P i τ ⋙ P i σ = P i (σ * τ)} (c : ∀ i, ActedObject (P i) (hP i))
  {Q : ∀ i, H i → B i ⥤ B i} {hQ : ∀ i σ τ, Q i τ ⋙ Q i σ = Q i (σ * τ)} {t : ∀ i, C i ⥤ B i}
  (ht : ∀ i σ, P i σ ⋙ t i = t i ⋙ Q i σ) {R : ∀ i, A ⥤ B i} (hR : ∀ i σ, R i ⋙ Q i σ = R i)
  {p : D ⥤ A} {r : ∀ i, D ⥤ C i} (hr : ∀ i σ, r i ⋙ P i σ = r i) {q : ∀ i, D ⥤ B i}
  (hq : ∀ i, p ⋙ R i = q i) (hq' : ∀ i, r i ⋙ t i = q i) {b : A}
  {w : ∀ i, (t i).obj (c i).obj ⟶ (R i).obj b}
  (hw : ∀ i, (((c i).map (t i) (hQ := hQ i) (ht i)).onArrows (hR i)).IsInvariant (w i))

include hw in
/-- **Arrows out of an object with a universal family of invariant arrows.** -/
theorem exists_equiv_of_existsUnique [∀ i, (t i).Full] [∀ i, (t i).Faithful] (N : D)
    (h : ∀ x : ∀ i, (t i).obj (c i).obj ⟶ (R i).obj (p.obj N),
      (∀ i, (((c i).map (t i) (hQ := hQ i) (ht i)).onArrows (hR i)).IsInvariant (x i)) →
        ∃! φ : b ⟶ p.obj N, ∀ i, w i ≫ (R i).map φ = x i) :
    ∃ e : (b ⟶ p.obj N) ≃ {x : ∀ i, (c i).obj ⟶ (r i).obj N //
        ∀ i, ((c i).onArrows (hr i)).IsInvariant (x i)},
      ∀ φ i, w i ≫ restrictArrow (R i) (hq i) φ = restrictArrow (t i) (hq' i) ((e φ).1 i) := by
  obtain rfl : (fun i => p ⋙ R i) = q := funext hq
  have hT (i) : Function.Bijective fun x : (c i).obj ⟶ (r i).obj N =>
      restrictArrow (t i) (hq' i) x :=
    (eqToIso (Functor.congr_obj (hq' i) N)).homToEquiv.bijective.comp
      ⟨(t i).map_injective, (t i).map_surjective⟩
  have hinv (i) (x : (c i).obj ⟶ (r i).obj N) :
      (((c i).map (t i) (hQ := hQ i) (ht i)).onArrows (hR i)).IsInvariant (X := p.obj N)
        (restrictArrow (t i) (hq' i) x) ↔ ((c i).onArrows (hr i)).IsInvariant x :=
    (c i).map_isInvariant (t i) (ht i) (hr i) (hq' i)
      (fun σ => congrArg (p ⋙ ·) (hR i σ)) inferInstance x
  have hw' (φ : b ⟶ p.obj N) (i) := (hw i).comp φ
  choose x hx using fun (φ : b ⟶ p.obj N) i => (hT i).2 (w i ≫ (R i).map φ)
  refine ⟨Equiv.ofBijective (fun φ => ⟨x φ, fun i => (hinv i _).1 ?_⟩)
    ⟨fun φ ψ e => ?_, fun y => ?_⟩, fun φ i => ?_⟩
  · exact (congrArg (((c i).map (t i) (hQ := hQ i) (ht i)).onArrows (hR i)).IsInvariant
      (hx φ i)).mpr (hw' φ i)
  · refine (h _ (hw' ψ)).unique (fun i => ?_) fun i => rfl
    exact (hx φ i).symm.trans ((congrArg _ (congrFun (congrArg Subtype.val e) i)).trans (hx ψ i))
  · obtain ⟨φ, hφ, -⟩ := h (fun i => restrictArrow (t i) (hq' i) (y.1 i))
      fun i => (hinv i _).2 (y.2 i)
    exact ⟨φ, Subtype.ext (funext fun i => (hT i).1 ((hx φ i).trans (hφ i)))⟩
  · refine Eq.trans ?_ (hx φ i).symm
    simp [restrictArrow]

include hw in
/-- **Arrows out of an object that is a sum on strata** are families of invariant arrows. -/
theorem exists_equiv_of_strata [Preadditive A] [IsIdempotentComplete A]
    [HasColimitsOfShape (Discrete I) A] [∀ i, Finite (H i)] [∀ i, (t i).Full] [∀ i, (t i).Faithful]
    (hu : ∀ i, ∃ (G : A) (u : (t i).obj (c i).obj ⟶ (R i).obj G), (R i).IsUniversalArrowTo u)
    (hG : ∀ n : ℕ, n ≠ 0 → ∀ X : A, IsIso (n • 𝟙 X)) {κ : Type*} {U : κ → Type*}
    [∀ s, Category* (U s)] (J : ∀ s, A ⥤ U s) [∀ s, PreservesColimitsOfShape (Discrete I) (J s)]
    (hJ : ∀ {X Y : A} (f : X ⟶ Y), (∀ s, IsIso ((J s).map f)) → IsIso f) {E : κ → I → Type*}
    {S : ∀ s i, E s i → (B i ⥤ U s)} (hS : ∀ s i f, R i ⋙ S s i f = J s)
    (hE : ∀ s i {G : A} {u : (t i).obj (c i).obj ⟶ (R i).obj G}, (R i).IsUniversalArrowTo u →
      ∀ Z, Function.Bijective fun (φ : (J s).obj G ⟶ Z) f =>
        restrictArrow (S s i f) (hS s i f) u ≫ φ)
    (hb : ∀ s, ∃ (L : I → Type*) (v : ∀ i, L i → E s i),
      (∀ i f, ∃ l σ, Q i σ ⋙ S s i (v i l) = S s i f) ∧
        Nonempty (IsColimit (Cofan.mk ((J s).obj b) fun l : Σ i, L i =>
          restrictArrow (S s l.1 (v l.1 l.2)) (hS _ _ _) (w l.1)))) (N : D) :
    ∃ e : (b ⟶ p.obj N) ≃ {x : ∀ i, (c i).obj ⟶ (r i).obj N //
        ∀ i, ((c i).onArrows (hr i)).IsInvariant (x i)},
      ∀ φ i, w i ≫ restrictArrow (R i) (hq i) φ = restrictArrow (t i) (hq' i) ((e φ).1 i) := by
  have := fun i => Fintype.ofFinite (H i)
  choose G u hu using hu
  refine exists_equiv_of_existsUnique c ht hR hr hq hq' hw N fun x hx => ?_
  refine existsUnique_of_strata _ hu (fun i => hG _ Fintype.card_ne_zero _) hw J hJ
    (fun s Z ψ hψ => ?_) x hx
  obtain ⟨L, v, hv, ⟨hc⟩⟩ := hb s
  refine existsUnique_on_stratum _ hu hw (hS s) (fun i Z => hE s i (hu i) Z) v (fun i f => ?_)
    (fun Z => ⟨fun φ ψ h => Cofan.IsColimit.hom_ext hc _ _ fun l => congrFun h l, fun y =>
      ⟨Cofan.IsColimit.desc hc y, funext fun l => Cofan.IsColimit.fac hc y l⟩⟩) Z ψ hψ
  obtain ⟨l, σ, h⟩ := hv i f
  obtain ⟨τ, hτ, h'⟩ := ((c i).map (t i) (hQ := hQ i) (ht i)).exists_restrictArrow_act (hR i) σ h
    (hS s i (v i l)) (hS s i f)
  exact ⟨l, σ, τ, hτ, h'⟩

end SatakeTheory.MainEquivalence
