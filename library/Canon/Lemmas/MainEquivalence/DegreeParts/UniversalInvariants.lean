import Canon.Lemmas.MainEquivalence.DegreeParts.InvariantSums
import Canon.Lemmas.MainEquivalence.DegreeParts.SymmetricObjects

/-!
# Universal invariant arrows

Groups act on arrows from objects `c i` to the values of functors `f i` at one object.  Invariant
arrows `c i ⟶ f i P` are jointly universal when all families of invariant arrows to values come from
a unique arrow out of `P`, so `P` is the sum of the invariants of the left adjoints at the `c i`.
Such arrows restrict along squares of functors that keep couniversal arrows, for example those of
a smooth map.  They descend to universal arrows when the objects with actions descend.

Original citation: Mac Lane, Categories for the Working Mathematician.
See more: Adámek, Herrlich and Strecker, Abstract and Concrete Categories: The Joy of Cats,
Definitions 8.30 and 8.40.

## Main definitions

* `SatakeTheory.MainEquivalence.IsUniversalInvariant`: jointly universal invariant arrows.
* `SatakeTheory.MainEquivalence.squareArrow`: the restriction of an arrow along a square.

## Main results

* `IsInvariantSum.isUniversalInvariant`: sums of invariants of universal arrows.
* `IsUniversalInvariant.squareArrow`: restriction along squares.
* `IsUniversalInvariant.exists_isUniversalArrowTo`: descent.
-/

open CategoryTheory

namespace SatakeTheory.MainEquivalence

variable {B C I : Type*} [Category* B] [Category* C] {H : I → Type*} [∀ i, Group (H i)]

section Sums

variable {D : I → Type*} [∀ i, Category* (D i)]

/-- Arrows from objects with actions to the values of one object are **jointly universal** among
invariant arrows. -/
def IsUniversalInvariant {f : ∀ i, B ⥤ D i} {c : ∀ i, D i} (a : ∀ i, ArrowAction (f i) (c i) (H i))
    {P : B} (t : ∀ i, c i ⟶ (f i).obj P) : Prop :=
  (∀ i, (a i).IsInvariant (t i)) ∧ ∀ ⦃R : B⦄ (x : ∀ i, c i ⟶ (f i).obj R),
    (∀ i, (a i).IsInvariant (x i)) → ∃! φ : P ⟶ R, ∀ i, t i ≫ (f i).map φ = x i

/-- The sum of the invariants of universal arrows. -/
theorem IsInvariantSum.isUniversalInvariant {f : ∀ i, B ⥤ D i} {c : ∀ i, D i}
    (a : ∀ i, ArrowAction (f i) (c i) (H i)) {G : I → B} {u : ∀ i, c i ⟶ (f i).obj (G i)}
    (hu : ∀ i, (f i).IsUniversalArrowTo (u i)) {P : B} {ω : ∀ i, G i ⟶ P}
    (h : IsInvariantSum (fun i => (a i).move (hu i)) ω) :
    IsUniversalInvariant a fun i => u i ≫ (f i).map (ω i) := by
  refine ⟨fun i => ((a i).isInvariant_iff (hu i) _).2 (h.1 i), fun R x hx => ?_⟩
  choose ψ hψ using fun i => (hu i R).2 (x i)
  obtain ⟨φ, hφ, hφ'⟩ := h.2 ψ fun i => ((a i).isInvariant_iff (hu i) _).1
    ((congrArg (a i).IsInvariant (hψ i)).mpr (hx i))
  have key (i) (χ : P ⟶ R) : (u i ≫ (f i).map (ω i)) ≫ (f i).map χ = u i ≫ (f i).map (ω i ≫ χ) := by
    rw [Category.assoc, Functor.map_comp]
  refine ⟨φ, fun i => (key i φ).trans ((congrArg (u i ≫ (f i).map ·) (hφ i)).trans (hψ i)),
    fun χ hχ => hφ' χ fun i => (hu i R).1 ((key i χ).symm.trans ((hχ i).trans (hψ i).symm))⟩

end Sums

section Restrict

variable {D E : Type*} [Category* D] [Category* E] {f : B ⥤ D} {a : D ⥤ E} {p : B ⥤ C} {g : C ⥤ E}

/-- The restriction of an arrow along a square. -/
def squareArrow (w : f ⋙ a = p ⋙ g) {c : D} {R : B} (x : c ⟶ f.obj R) : a.obj c ⟶ g.obj (p.obj R) :=
  a.map x ≫ eqToHom (Functor.congr_obj w R)

theorem squareArrow_comp (w : f ⋙ a = p ⋙ g) {c : D} {R R' : B} (x : c ⟶ f.obj R) (φ : R ⟶ R') :
    squareArrow w (x ≫ f.map φ) = squareArrow w x ≫ g.map (p.map φ) := by
  have h := Functor.congr_hom w φ
  simp only [Functor.comp_map] at h
  simp [squareArrow, h]

/-- All couniversal arrows stay so along a square if one does. -/
theorem bijective_squareArrow (w : f ⋙ a = p ⋙ g) {N : C} {R R' : B} {ε : p.obj R ⟶ N}
    {ε' : p.obj R' ⟶ N} (h : ∀ M, Function.Bijective fun φ : M ⟶ R => p.map φ ≫ ε)
    (h' : ∀ M, Function.Bijective fun φ : M ⟶ R' => p.map φ ≫ ε')
    (hw : ∀ M, Function.Bijective fun φ : M ⟶ f.obj R' => squareArrow w φ ≫ g.map ε') (M : D) :
    Function.Bijective fun φ : M ⟶ f.obj R => squareArrow w φ ≫ g.map ε := by
  obtain ⟨e, he⟩ := (h' R).2 ε
  obtain ⟨e', he'⟩ := (h R').2 ε'
  simp only at he he'
  have : IsIso e := ⟨e', (h R).1 (by simp [he, he']), (h' R').1 (by simp [he, he'])⟩
  have h₁ : Function.Bijective fun φ : M ⟶ f.obj R => φ ≫ f.map e :=
    (asIso (f.map e)).homToEquiv.bijective
  refine (congrArg Function.Bijective (funext fun φ => ?_)).mp ((hw M).comp h₁)
  simp only [Function.comp_apply]
  rw [squareArrow_comp, Category.assoc, ← Functor.map_comp, he]

/-- Couniversal arrows along a square stay so along a fully faithful functor. -/
theorem bijective_squareArrow_comp (w : f ⋙ a = p ⋙ g) {E' : Type*} [Category* E'] (K : E ⥤ E')
    [K.Full] [K.Faithful] {a' : D ⥤ E'} {g' : C ⥤ E'} (ha : a' = a ⋙ K) (hg : g' = g ⋙ K)
    (w' : f ⋙ a' = p ⋙ g') {M : D} {R : B} {N : C} {ε : p.obj R ⟶ N}
    (h : Function.Bijective fun φ : M ⟶ f.obj R => squareArrow w φ ≫ g.map ε) :
    Function.Bijective fun φ : M ⟶ f.obj R => squareArrow w' φ ≫ g'.map ε := by
  subst ha hg
  refine (congrArg Function.Bijective (funext fun φ => ?_)).mp
    (Function.Bijective.comp ⟨K.map_injective, K.map_surjective⟩ h)
  simp [squareArrow, eqToHom_map]

variable {H : Type*} [Group H] {P : H → D ⥤ D} {hP : ∀ σ τ, P τ ⋙ P σ = P (σ * τ)}
  {Q : H → E ⥤ E} {hQ : ∀ σ τ, Q τ ⋙ Q σ = Q (σ * τ)}

/-- Restriction respects the actions. -/
theorem ActedObject.act_squareArrow (c : ActedObject P hP) (w : f ⋙ a = p ⋙ g)
    (ha : ∀ σ, P σ ⋙ a = a ⋙ Q σ) (hf : ∀ σ, f ⋙ P σ = f) (hg : ∀ σ, g ⋙ Q σ = g) (σ : H) {R : B}
    (x : c.obj ⟶ f.obj R) : ((c.map a (hQ := hQ) ha).onArrows hg).act σ (squareArrow w x) =
      squareArrow w ((c.onArrows hf).act σ x) := by
  have h := Functor.congr_hom (ha σ) x
  simp only [Functor.comp_map] at h
  simp only [onArrows, map, restrictArrow, squareArrow, Iso.trans_hom, Functor.mapIso_hom,
    eqToIso.hom, Functor.map_comp, eqToHom_map, Category.assoc, h]
  simp

end Restrict

section Family

variable {D : I → Type*} [∀ i, Category* (D i)] {E : Type*} [Category* E] {f : ∀ i, B ⥤ D i}
  {i₀ : I} {P : ∀ i, H i → D i ⥤ D i} {hP : ∀ i σ τ, P i τ ⋙ P i σ = P i (σ * τ)} {Q : H i₀ → E ⥤ E}
  {hQ : ∀ σ τ, Q τ ⋙ Q σ = Q (σ * τ)} {a : D i₀ ⥤ E} {p : B ⥤ C} {g : C ⥤ E}
  (c : ∀ i, ActedObject (P i) (hP i)) (w : f i₀ ⋙ a = p ⋙ g) (ha : ∀ σ, P i₀ σ ⋙ a = a ⋙ Q σ)
  (hf : ∀ i σ, f i ⋙ P i σ = f i) (hg : ∀ σ, g ⋙ Q σ = g)

/-- **One of a family of universal invariant arrows restricts** along a square to a universal
invariant arrow if there are no other arrows from the other members to direct images. -/
theorem IsUniversalInvariant.squareArrow {X : B} {t : ∀ i, (c i).obj ⟶ (f i).obj X}
    (ht : IsUniversalInvariant (fun i => (c i).onArrows (hf i)) t)
    (h : ∀ N : C, ∃ (R : B) (ε : p.obj R ⟶ N),
      (∀ M, Function.Bijective fun φ : M ⟶ R => p.map φ ≫ ε) ∧
      (∀ M, Function.Bijective fun φ : M ⟶ (f i₀).obj R =>
        MainEquivalence.squareArrow w φ ≫ g.map ε) ∧
      ∀ i, i ≠ i₀ → ∀ M, Nonempty (Unique (M ⟶ (f i).obj R))) :
    IsUniversalInvariant (fun _ : Unit => ((c i₀).map a (hQ := hQ) ha).onArrows hg)
      fun _ => MainEquivalence.squareArrow w (t i₀) := by
  have key (σ) {R : B} (x : (c i₀).obj ⟶ (f i₀).obj R) :=
    (c i₀).act_squareArrow w (hQ := hQ) ha (hf i₀) hg σ x
  refine ⟨fun _ σ => (key σ _).trans (congrArg _ (ht.1 i₀ σ)), fun N z hz => ?_⟩
  obtain ⟨R, ε, h₁, h₂, h₃⟩ := h N
  obtain ⟨x₀, hx₀⟩ := (h₂ (c i₀).obj).2 (z ())
  have h₄ (φ : X ⟶ R) : MainEquivalence.squareArrow w (t i₀) ≫ g.map (p.map φ ≫ ε) =
      MainEquivalence.squareArrow w (t i₀ ≫ (f i₀).map φ) ≫ g.map ε := by
    rw [squareArrow_comp, Functor.map_comp, Category.assoc]
  have h₅ (i) (hi : i ≠ i₀) (x y : (c i).obj ⟶ (f i).obj R) : x = y :=
    have ⟨_⟩ := h₃ i hi (c i).obj
    Subsingleton.elim _ _
  classical
  let x (i) : (c i).obj ⟶ (f i).obj R :=
    if hi : i = i₀ then hi ▸ x₀ else (h₃ i hi (c i).obj).some.default
  have hx : x i₀ = x₀ := dif_pos rfl
  obtain ⟨φ, hφ, hu⟩ := ht.2 x fun i σ => by
    by_cases hi : i = i₀
    · subst hi
      rw [hx]
      exact (h₂ (c i).obj).1 ((congrArg (· ≫ g.map ε) (key σ x₀).symm).trans
        ((ArrowAction.act_comp _ _ _ _).symm.trans ((congrArg _ hx₀).trans
          ((hz () σ).trans hx₀.symm))))
    · exact h₅ i hi _ _
  refine ⟨p.map φ ≫ ε, fun _ => (h₄ φ).trans ((congrArg (fun y =>
    MainEquivalence.squareArrow w y ≫ g.map ε) ((hφ i₀).trans hx)).trans hx₀), fun ψ hψ => ?_⟩
  obtain ⟨φ', rfl⟩ := (h₁ X).2 ψ
  refine congrArg (p.map · ≫ ε) (hu φ' fun i => ?_)
  by_cases hi : i = i₀
  · subst hi
    exact ((h₂ (c i).obj).1 ((h₄ φ').symm.trans ((hψ ()).trans hx₀.symm))).trans hx.symm
  · exact h₅ i hi _ _

end Family

section Descent

variable {S C U E : Type*} [Category* S] [Category* C] [Category* U] [Category* E] {H : Type*}
  [Group H] {Q : H → E ⥤ E} {hQ : ∀ σ τ, Q τ ⋙ Q σ = Q (σ * τ)} {g : C ⥤ E} {Θ : S ⥤ C} {G : S ⥤ U}
  {π : U ⥤ E} (w : Θ ⋙ g = G ⋙ π) (c : ActedObject Q hQ) (hg : ∀ σ, g ⋙ Q σ = g)
  (hπ : ∀ σ, π ⋙ Q σ = π)

theorem ActedObject.isInvariant_squareArrow {N : S} (x : c.obj ⟶ g.obj (Θ.obj N)) :
    (c.onArrows hπ).IsInvariant (x ≫ eqToHom (Functor.congr_obj w N)) ↔
      (c.onArrows hg).IsInvariant x := by
  refine forall_congr' fun σ => ?_
  have h : (c.onArrows hπ).act σ (x ≫ eqToHom (Functor.congr_obj w N)) =
      (c.onArrows hg).act σ x ≫ eqToHom (Functor.congr_obj w N) := by
    simp [onArrows, restrictArrow, eqToHom_map]
  rw [h]
  exact cancel_mono _

/-- **Universal invariant arrows descend** to universal arrows, if the object with an action
descends. -/
theorem IsUniversalInvariant.exists_isUniversalArrowTo [Θ.IsEquivalence] {X' : C}
    {t : c.obj ⟶ g.obj X'}
    (ht : IsUniversalInvariant (fun _ : Unit => c.onArrows hg) fun _ => t) {K : U}
    {e : c.obj ⟶ π.obj K} (he : (c.onArrows hπ).IsInvariant e)
    (h : ∀ {N : U} {φ : c.obj ⟶ π.obj N}, (c.onArrows hπ).IsInvariant φ →
      ∃! ψ : K ⟶ N, e ≫ π.map ψ = φ) {X : S} (β : X' ≅ Θ.obj X) :
    ∃ u : K ⟶ G.obj X, G.IsUniversalArrowTo u ∧
      e ≫ π.map u = t ≫ g.map β.hom ≫ eqToHom (Functor.congr_obj w X) := by
  have h₁ {N : S} (φ : X ⟶ N) : eqToHom (Functor.congr_obj w X) ≫ π.map (G.map φ) =
      g.map (Θ.map φ) ≫ eqToHom (Functor.congr_obj w N) := by
    have := Functor.congr_hom w φ
    simp only [Functor.comp_map] at this
    simp [this]
  obtain ⟨u, hu, -⟩ := h (φ := t ≫ g.map β.hom ≫ eqToHom (Functor.congr_obj w X)) (by
    have := (c.isInvariant_squareArrow w hg hπ (t ≫ g.map β.hom)).2 ((ht.1 ()).comp β.hom)
    rwa [Category.assoc] at this)
  refine ⟨u, fun N => ?_, hu⟩
  have h₂ (φ : X ⟶ N) : e ≫ π.map (u ≫ G.map φ) =
      (t ≫ g.map (β.hom ≫ Θ.map φ)) ≫ eqToHom (Functor.congr_obj w N) := by
    rw [Functor.map_comp, ← Category.assoc, hu, Functor.map_comp]
    simp only [Category.assoc]
    rw [h₁]
  refine ⟨fun φ φ' hφ => Θ.map_injective ((cancel_epi β.hom).1 ?_), fun ψ => ?_⟩
  · have h₃ := (h₂ φ).symm.trans ((congrArg (e ≫ π.map ·) hφ).trans (h₂ φ'))
    exact (ht.2 (fun _ => t ≫ g.map (β.hom ≫ Θ.map φ)) fun _ => (ht.1 ()).comp _).unique
      (fun _ => rfl) fun _ => ((cancel_mono _).1 h₃).symm
  · obtain ⟨χ, hχ, -⟩ := ht.2 (R := Θ.obj N)
      (fun _ => e ≫ π.map ψ ≫ eqToHom (Functor.congr_obj w N).symm) fun _ =>
        (c.isInvariant_squareArrow w hg hπ _).1 (by simpa using he.comp ψ)
    refine ⟨Θ.preimage (β.inv ≫ χ), (h (he.comp ψ)).unique ((h₂ _).trans ?_) rfl⟩
    rw [Functor.map_preimage, Iso.hom_inv_id_assoc, hχ ()]
    simp

end Descent

end SatakeTheory.MainEquivalence
