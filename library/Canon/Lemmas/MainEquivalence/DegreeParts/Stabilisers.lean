import Canon.Lemmas.MainEquivalence.DegreeParts.KeptInvariants

/-!
# Universal invariant arrows at the points of an orbit

A finite group acts on an object `c` over functors that permute the points of a fibre.  If the
points are the orbit of one of them, then the universal invariant arrow from `c` is, at this point,
the universal arrow that the stabiliser fixes.

See more: Grothendieck, *Sur quelques points d'algèbre homologique*, Chapter 5.

## Main definition

* `SatakeTheory.MainEquivalence.ActedObject.fixedMove`: the action of a stabiliser.

## Main result

* `SatakeTheory.MainEquivalence.ActedObject.existsUnique_restrictArrow_comp`
-/

open CategoryTheory Limits

namespace SatakeTheory.MainEquivalence

variable {A B C G U E H : Type*} [Category* A] [Category* B] [Category* C] [Category* G]
  [Category* U] [Group H] {P : H → C ⥤ C} {hP : ∀ σ τ, P τ ⋙ P σ = P (σ * τ)}
  (c : ActedObject P hP)

namespace ActedObject

/-- The action of an element that fixes a point on the value at this point. -/
def fixedMove {S₀ : C ⥤ U} {σ : H} (h : P σ ⋙ S₀ = S₀) : S₀.obj c.obj ⟶ S₀.obj c.obj :=
  S₀.map (c.move σ).hom ≫ eqToHom (Functor.congr_obj h c.obj)

/-- Composites with elements that fix a point. -/
theorem exists_fixedMove_comp {S₀ : C ⥤ U} {σ τ ρ : H} (h : P σ ⋙ S₀ = S₀) (hρ : σ * τ = ρ) :
    ∃ e, c.fixedMove h ≫ S₀.map (c.move τ).hom = S₀.map (c.move ρ).hom ≫ eqToHom e := by
  subst hρ
  have h₁ := Functor.congr_hom h (c.move τ).hom
  rw [Functor.comp_map] at h₁
  refine ⟨(Functor.congr_obj ((congrArg (· ⋙ S₀) (hP σ τ)).symm.trans
    (congrArg (P τ ⋙ ·) h)) c.obj), ?_⟩
  rw [c.move_mul, restrictArrow, Functor.map_comp, Functor.map_comp, h₁, fixedMove]
  simp [eqToHom_map]

/-- **Stabilisers act** on the value at a point. -/
theorem fixedMove_mul {S₀ : C ⥤ U} {σ τ : H} (h : P σ ⋙ S₀ = S₀) (h' : P τ ⋙ S₀ = S₀)
    (h'' : P (σ * τ) ⋙ S₀ = S₀) : c.fixedMove h'' = c.fixedMove h ≫ c.fixedMove h' := by
  obtain ⟨_, e⟩ := c.exists_fixedMove_comp h (rfl : σ * τ = _)
  have h₁ : c.fixedMove h' = S₀.map (c.move τ).hom ≫ eqToHom (Functor.congr_obj h' c.obj) := rfl
  rw [h₁, ← Category.assoc, e, Category.assoc, eqToHom_trans]
  rfl

/-- Elements that act trivially at a point. -/
theorem fixedMove_eq_id {S₀ : C ⥤ U} {σ : H} (h : P σ ⋙ S₀ = S₀)
    (hσ : ∃ e, S₀.map (c.move σ).hom = eqToHom e) : c.fixedMove h = 𝟙 _ := by
  obtain ⟨e, he⟩ := hσ
  rw [fixedMove, he, eqToHom_trans, eqToHom_refl]

/-- The action of a stabiliser on an image. -/
theorem fixedMove_map {t : C ⥤ B} {Q : H → B ⥤ B} {hQ : ∀ σ τ, Q τ ⋙ Q σ = Q (σ * τ)}
    (ht : ∀ σ, P σ ⋙ t = t ⋙ Q σ) {b : B ⥤ G} {σ : H} (h : Q σ ⋙ b = b)
    (h' : P σ ⋙ t ⋙ b = t ⋙ b) : (c.map t (hQ := hQ) ht).fixedMove h = c.fixedMove h' := by
  simp only [fixedMove, map, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Functor.map_comp,
    eqToHom_map, Category.assoc]
  exact congrArg (CategoryStruct.comp _) (eqToHom_trans _ _)

/-- The action of a stabiliser after a functor. -/
theorem fixedMove_comp {S₀ : C ⥤ U} {σ : H} (h : P σ ⋙ S₀ = S₀) {T : U ⥤ G}
    (h' : P σ ⋙ S₀ ⋙ T = S₀ ⋙ T) : c.fixedMove h' = T.map (c.fixedMove h) := by
  simp [fixedMove, eqToHom_map]

variable {R : A ⥤ C} (hR : ∀ σ, R ⋙ P σ = R)

/-- The action compares the restrictions of an arrow along functors that the group exchanges. -/
theorem restrictArrow_act {S S' : C ⥤ U} {J : A ⥤ U} (h₁ : R ⋙ S = J) (h₂ : R ⋙ S' = J) (σ : H)
    (h : P σ ⋙ S = S') {X : A} (x : c.obj ⟶ R.obj X) :
    restrictArrow S h₁ ((c.onArrows hR).act σ x) =
      (S.map (c.move σ).hom ≫ eqToHom (Functor.congr_obj h c.obj)) ≫ restrictArrow S' h₂ x := by
  have := restrictArrow_restrictArrow (hR σ) h₁ h h₂ x
  simp only [restrictArrow, onArrows, Functor.map_comp, Category.assoc] at this ⊢
  rw [this]

/-- Stabilisers fix the values of invariant arrows. -/
theorem fixedMove_comp_map {S₀ : C ⥤ U} {σ : H} (h : P σ ⋙ S₀ = S₀) {X : A} {x : c.obj ⟶ R.obj X}
    (hx : (c.onArrows hR).IsInvariant x) : c.fixedMove h ≫ S₀.map x = S₀.map x := by
  have := c.restrictArrow_act hR rfl rfl σ h x
  rw [hx σ] at this
  simpa [restrictArrow, fixedMove] using this.symm

/-- **Universal invariant arrows at the points of an orbit** are the universal arrows that the
stabiliser fixes. -/
theorem existsUnique_restrictArrow_comp {S₀ : C ⥤ A} (hS₀ : R ⋙ S₀ = 𝟭 A) {S : E → (C ⥤ A)}
    (hS : ∀ e, R ⋙ S e = 𝟭 A)
    (hE : ∀ X, Function.Bijective fun (x : c.obj ⟶ R.obj X) e => restrictArrow (S e) (hS e) x)
    {m : H → E} (hm : Function.Surjective m) (h : ∀ σ, P σ ⋙ S₀ = S (m σ)) {X : A}
    {κ : c.obj ⟶ R.obj X} (hκ : IsUniversalInvariant (fun _ : Unit => c.onArrows hR) fun _ => κ)
    {Z : A} {χ : S₀.obj c.obj ⟶ Z}
    (hχ : ∀ σ τ, m σ = m τ → ∃ h : P (σ * τ⁻¹) ⋙ S₀ = S₀, c.fixedMove h ≫ χ = χ) :
    ∃! ψ : X ⟶ Z, restrictArrow S₀ hS₀ κ ≫ ψ = χ := by
  let a := c.onArrows hR
  have ht (σ e) (he : m σ = e) : ∃ t : S₀.obj c.obj ⟶ (S e).obj c.obj, IsIso t ∧ t =
      S₀.map (c.move σ).hom ≫ eqToHom (Functor.congr_obj ((h σ).trans (congrArg S he)) c.obj) :=
    ⟨_, inferInstance, rfl⟩
  choose t ht ht' using ht
  have hr (σ e) (he : m σ = e) {Y : A} (x : c.obj ⟶ R.obj Y) :
      restrictArrow S₀ hS₀ (a.act σ x) = t σ e he ≫ restrictArrow (S e) (hS e) x := by
    rw [ht']
    exact c.restrictArrow_act hR hS₀ (hS e) σ ((h σ).trans (congrArg S he)) x
  have hts (σ τ) (hτ : m τ = m σ) : t σ (m σ) rfl ≫ inv (t τ (m σ) hτ) ≫ χ = χ := by
    obtain ⟨hρ, hχ⟩ := hχ σ τ hτ.symm
    obtain ⟨_, e⟩ := c.exists_fixedMove_comp hρ (inv_mul_cancel_right σ τ)
    have : t σ (m σ) rfl = c.fixedMove hρ ≫ t τ (m σ) hτ := by
      rw [ht', ht', ← Category.assoc, e, Category.assoc, eqToHom_trans]
    rw [this, Category.assoc, IsIso.hom_inv_id_assoc, hχ]
  choose s hs using hm
  have hi {Y : A} {x y : c.obj ⟶ R.obj Y}
      (h : ∀ σ, restrictArrow S₀ hS₀ (a.act σ x) = restrictArrow S₀ hS₀ (a.act σ y)) : x = y := by
    refine (hE Y).1 (funext fun e => (cancel_epi (t (s e) e (hs e))).1 ?_)
    rw [← hr, ← hr, h]
  have hφ (ψ : X ⟶ Z) (σ) : restrictArrow S₀ hS₀ (a.act σ (κ ≫ R.map ψ)) =
      restrictArrow S₀ hS₀ κ ≫ ψ := by
    rw [((hκ.1 ()).comp ψ) σ, restrictArrow_comp, Functor.id_map]
  obtain ⟨x, hx⟩ := (hE Z).2 fun e => inv (t (s e) e (hs e)) ≫ χ
  have hx' (σ) : restrictArrow S₀ hS₀ (a.act σ x) = χ := by
    have h₁ : restrictArrow (S (m σ)) (hS (m σ)) x = _ := congrFun hx (m σ)
    rw [hr σ _ rfl, h₁, hts σ _ (hs (m σ))]
  have hi' : a.IsInvariant x := fun τ => hi fun σ => by
    rw [← a.act_mul, hx', hx']
  obtain ⟨ψ, hψ, hψ'⟩ := hκ.2 (fun _ => x) fun _ => hi'
  refine ⟨ψ, ?_, fun ψ' e => hψ' ψ' fun _ => hi fun σ => (hφ ψ' σ).trans (e.trans (hx' σ).symm)⟩
  have := restrictArrow_comp S₀ hS₀ κ ψ
  rw [hψ (), ← hi' 1, hx'] at this
  exact this.symm

/-- The universal arrow at a point, from that of an inverse image. -/
theorem existsUnique_map_of_squareArrow {D : Type*} [Category* D] {t : C ⥤ B} {Q : H → B ⥤ B}
    {hQ : ∀ σ τ, Q τ ⋙ Q σ = Q (σ * τ)} (ht : ∀ σ, P σ ⋙ t = t ⋙ Q σ) {p : A ⥤ D} {g : D ⥤ B}
    {w : R ⋙ t = p ⋙ g} {b : B ⥤ G} {j : C ⥤ G} (h : t ⋙ b = j) {N : Set H} {X : A}
    {κ : c.obj ⟶ R.obj X} {Z : G} (hb : ∀ χ : b.obj (t.obj c.obj) ⟶ Z,
      (∀ σ ∈ N, ∀ h, (c.map t (hQ := hQ) ht).fixedMove (S₀ := b) (σ := σ) h ≫ χ = χ) →
        ∃! ψ, b.map (squareArrow w κ) ≫ ψ = χ) {χ : j.obj c.obj ⟶ Z}
    (hχ : ∀ σ ∈ N, ∀ h, c.fixedMove (S₀ := j) (σ := σ) h ≫ χ = χ) : ∃! ψ, j.map κ ≫ ψ = χ := by
  subst h
  obtain ⟨ψ, hψ, hψ'⟩ := hb χ fun σ hσ h => by
    rw [c.fixedMove_map ht h ((congrArg (· ⋙ b) (ht σ)).trans (congrArg (t ⋙ ·) h))]
    exact hχ σ hσ _
  have e (ψ : b.obj (g.obj (p.obj X)) ⟶ Z) : b.map (squareArrow w κ) ≫ ψ =
      (t ⋙ b).map κ ≫ eqToHom (congrArg b.obj (Functor.congr_obj w X)) ≫ ψ := by
    simp [squareArrow, eqToHom_map]
  refine ⟨_, (e ψ).symm.trans hψ, fun ψ' h' => ?_⟩
  rw [← hψ' (eqToHom (congrArg b.obj (Functor.congr_obj w X).symm) ≫ ψ') ((e _).trans (by simpa)),
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

end ActedObject

section Sections

variable [Preadditive A] [IsIdempotentComplete A] [Finite H] {Y X : A} {m : H → (Y ⟶ Y)}

/-- **The invariants of an object with an action of a finite group** are a direct summand through
which the arrows that the group fixes factor. -/
theorem exists_summand_of_comp_eq (hm : ∀ σ τ, m (σ * τ) = m σ ≫ m τ)
    (hY : ∀ n : ℕ, n ≠ 0 → IsIso (n • 𝟙 Y)) {κ : Y ⟶ X} (hκ : ∀ σ, m σ ≫ κ = κ) :
    ∃ (Y' : A) (i : Y' ⟶ Y) (p : Y ⟶ Y') (g : Y' ⟶ X),
      i ≫ p = 𝟙 Y' ∧ (∀ σ, m σ ≫ p = p) ∧ p ≫ g = κ := by
  have := Fintype.ofFinite H
  have hu : (𝟭 A).IsUniversalArrowTo (𝟙 Y) := fun X =>
    ⟨fun φ ψ h => by simpa using h, fun φ => ⟨φ, by simp⟩⟩
  have hb (σ) : (precompAction m hm).move hu σ = m σ := by
    simpa [precompAction] using (precompAction m hm).comp_move hu σ
  have hn := hY _ (Fintype.card_ne_zero (α := H))
  obtain ⟨Y', i, p, hip, hp, hs⟩ := (precompAction m hm).exists_invariants hu hn
  simp only [hb] at hp hs
  obtain ⟨g, hg, -⟩ := existsUnique_comp_eq hip hs hn κ hκ
  exact ⟨Y', i, p, g, hip, hp, hg⟩

omit [Preadditive A] [IsIdempotentComplete A] [Group H] [Finite H] in
/-- The arrow from the summand of invariants is an isomorphism after a functor if `κ` becomes the
universal arrow that the group fixes. -/
theorem isIso_map_of_existsUnique {Y' : A} {i : Y' ⟶ Y} {p : Y ⟶ Y'} {g : Y' ⟶ X} {κ : Y ⟶ X}
    (hip : i ≫ p = 𝟙 Y') (hp : ∀ σ, m σ ≫ p = p) (hg : p ≫ g = κ) (T : A ⥤ U)
    (h : ∀ {Z} (χ : T.obj Y ⟶ Z), (∀ σ, T.map (m σ) ≫ χ = χ) → ∃! ψ, T.map κ ≫ ψ = χ) :
    IsIso (T.map g) := by
  subst hg
  obtain ⟨ψ, hψ, -⟩ := h (T.map p) fun σ => by rw [← Functor.map_comp, hp]
  have hip' : T.map i ≫ T.map p = 𝟙 _ := by
    rw [← Functor.map_comp, hip, CategoryTheory.Functor.map_id]
  have h₁ : T.map g ≫ ψ = 𝟙 _ := by
    rw [← Category.id_comp (T.map g ≫ ψ), ← hip', Category.assoc, ← Category.assoc (T.map p),
      ← Functor.map_comp, hψ]
  refine ⟨ψ, h₁, (h (T.map (p ≫ g)) fun σ => ?_).unique ?_ (Category.comp_id _)⟩
  · rw [← Functor.map_comp, reassoc_of% hp]
  · rw [← Category.assoc, hψ, ← Functor.map_comp]

end Sections

end SatakeTheory.MainEquivalence
