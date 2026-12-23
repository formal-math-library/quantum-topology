import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ComparedValues
import Canon.Lemmas.MainEquivalence.Reducible.WordTransfers

/-!
# Comparisons of the values of words of one degree

Words may have values on two prestacks, and functors `J d` may take the objects of one category to
those of the other one.  Comparisons over a third prestack of the values of the words of degree `d`,
along `J d`, give natural bijections of the maps from words where they are isomorphisms.

## Main definitions

* `SatakeTheory.MainEquivalence.WordValues.Others.Along`: the comparisons.
* `SatakeTheory.MainEquivalence.WordValues.Others.Along.isoAlong`: the bijections.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

/-- Natural bijections along functors, from their inverses. -/
def WordMaps.IsoAlong.ofSymm {𝔚 𝒞 𝒩 : Type*} [Quiver 𝔚] [Category* 𝒞] [Category* 𝒩] {v : 𝔚 → 𝔚}
    {W' : 𝒞 ⥤ 𝒞} {Λ' : 𝒩 ⥤ 𝒩} {A : WordMaps 𝔚 v W'} {B : WordMaps 𝔚 v Λ'} {J : ℕ → 𝒞 ⥤ 𝒩}
    {τ : ∀ d, J (d + 1) ⋙ Λ' ⟶ W' ⋙ J d} {𝒪 : ℕ → ObjectProperty 𝒞} {E : ℕ → 𝔚 → Prop}
    (e : ∀ {d a T}, E d a → 𝒪 d T → B.Hom a ((J d).obj T) ≃ A.Hom a T)
    (e_comp : ∀ {d a T T'} (h : E d a) (hT : 𝒪 d T) (hT' : 𝒪 d T') r (f : T ⟶ T'),
      e h hT' (B.comp r ((J d).map f)) = A.comp (e h hT r) f)
    (e_map : ∀ {d a b} (h : E d a) (h' : E d b) (i : a ⟶ b) {T} (hT : 𝒪 d T) r,
      e h hT (B.map i r) = A.map i (e h' hT r))
    (e_step : ∀ {d a T} (h : E d a) (h' : E (d + 1) (v a)) (hT : 𝒪 (d + 1) T)
      (hT' : 𝒪 d (W'.obj T)) r,
      e h hT' (B.comp (B.step r) ((τ d).app T)) = A.step (e h' hT r)) :
    IsoAlong A B J τ 𝒪 E where
  equiv h hT := (e h hT).symm
  equiv_comp h hT hT' r f := (Equiv.symm_apply_eq _).2 (by simp [e_comp h hT hT'])
  equiv_map h h' i _ hT r := (Equiv.symm_apply_eq _).2 (by simp [e_map h h' i hT])
  equiv_step h h' hT hT' r := (Equiv.symm_apply_eq _).2 (by simp [e_step h h' hT hT'])

namespace WordValues.Others

variable {k : Type u} [Field k] [CharZero k] {G H Y : Prestack k} {𝔚 𝒞 𝒩 : Type*} [Quiver 𝔚]
  [Category* 𝒞] [Category* 𝒩] {v : 𝔚 → 𝔚} {W' : 𝒞 ⥤ 𝒞} {D : WordValues 𝔚 v W' G} {Λ' : 𝒩 ⥤ 𝒩}

/-- **Comparisons of the values of words along functors** `J d`, for the words with `E d a`. -/
structure Along (O : D.Others Λ' H) (J : ℕ → 𝒞 ⥤ 𝒩) (τ : ∀ d, J (d + 1) ⋙ Λ' ⟶ W' ⋙ J d)
    (E : ℕ → 𝔚 → Prop) (z : Y ⟶ H) (z' : Y ⟶ G) where
  /-- The maps of values. -/
  app {d : ℕ} {a : 𝔚} (_ : E d a) (T : 𝒞) : (colourPullback (prod.map z (𝟙 (D.tuples a)))).obj
    ((O.value a).obj ((J d).obj T)) ⟶ (colourPullback (prod.map z' (𝟙 _))).obj ((D.value a).obj T)
  naturality {d : ℕ} {a : 𝔚} (h : E d a) {T T' : 𝒞} (f : T ⟶ T') :
    (colourPullback _).map ((O.value a).map ((J d).map f)) ≫ app h T' =
      app h T ≫ (colourPullback _).map ((D.value a).map f)
  map_app {d : ℕ} {a b : 𝔚} (h : E d a) (h' : E d b) (i : a ⟶ b) (T : 𝒞) :
    squareArrow (pullback_map_comm z (D.tuplesMap i)) (𝟙 _) ≫
        (colourPullback _).map ((O.valueMap i).app ((J d).obj T)) ≫ app h T =
      squareArrow (pullback_map_comm z' (D.tuplesMap i)) (app h' T) ≫
        (colourPullback _).map ((D.valueMap i).app T)
  step_app {d : ℕ} {a : 𝔚} (h : E d a) (h' : E (d + 1) (v a)) (T : 𝒞) :
    squareArrow (pullback_map_comm z (D.stepMap a)) (𝟙 _) ≫
        (colourPullback _).map ((O.stepValue a).app ((J (d + 1)).obj T)) ≫
          (colourPullback _).map ((O.value a).map ((τ d).app T)) ≫ app h (W'.obj T) =
      squareArrow (pullback_map_comm z' (D.stepMap a)) (app h' T) ≫
        (colourPullback _).map ((D.stepValue a).app T)

variable {O : D.Others Λ' H} {J : ℕ → 𝒞 ⥤ 𝒩} {τ : ∀ d, J (d + 1) ⋙ Λ' ⟶ W' ⋙ J d}
  {E : ℕ → 𝔚 → Prop} {z : Y ⟶ H} {z' : Y ⟶ G} {𝒪 : ℕ → ObjectProperty 𝒞}

variable (c : O.Along J τ E z z')

namespace Along

/-- They commute with maps of words. -/
theorem along_valueMap {d : ℕ} {a b : 𝔚} (h : E d a) (h' : E d b) (i : a ⟶ b) (T : 𝒞)
    {M : sheafColours Y}
    (r : ExteriorHom z M (D.crystal b) ((O.value b).obj ((J d).obj T))) :
    ExteriorHom.along (D.tuplesMap i) (D.crystalMap i) ((O.valueMap i).app ((J d).obj T)) r ≫
      c.app h T = ExteriorHom.along (D.tuplesMap i) (D.crystalMap i) ((D.valueMap i).app T)
        (r ≫ c.app h' T) := by
  refine ExteriorHom.along_comp (D.tuplesMap i) (D.crystalMap i)
    (m := (O.valueMap i).app ((J d).obj T)) (n := (D.valueMap i).app T) (h := c.app h T)
    (h' := c.app h' T) ?_ r
  exact c.map_app h h' i T

/-- They commute with a further factor. -/
theorem along_stepValue {d : ℕ} {a : 𝔚} (h : E d a) (h' : E (d + 1) (v a)) (T : 𝒞)
    {M : sheafColours Y}
    (r : ExteriorHom z M (D.crystal (v a)) ((O.value (v a)).obj ((J (d + 1)).obj T))) :
    (ExteriorHom.along (D.stepMap a) (D.stepCrystal a) ((O.stepValue a).app ((J (d + 1)).obj T)) r ≫
        (colourPullback (prod.map z (𝟙 (D.tuples a)))).map ((O.value a).map ((τ d).app T))) ≫
      c.app h (W'.obj T) = ExteriorHom.along (D.stepMap a) (D.stepCrystal a)
        ((D.stepValue a).app T) (r ≫ c.app h' T) := by
  refine (Category.assoc _ _ _).trans (ExteriorHom.along_comp (D.stepMap a) (D.stepCrystal a)
    (m := (O.stepValue a).app ((J (d + 1)).obj T)) (n := (D.stepValue a).app T)
    (h := (colourPullback (prod.map z (𝟙 (D.tuples a)))).map ((O.value a).map ((τ d).app T)) ≫
      c.app h (W'.obj T)) (h' := c.app h' T) ?_ r)
  exact c.step_app h h' T

/-- They are natural. -/
theorem comp_naturality {d : ℕ} {a : 𝔚} (h : E d a) {T T' : 𝒞} (f : T ⟶ T') {M : sheafColours Y}
    (r : ExteriorHom z M (D.crystal a) ((O.value a).obj ((J d).obj T))) :
    (r ≫ (colourPullback (prod.map z (𝟙 (D.tuples a)))).map ((O.value a).map ((J d).map f))) ≫
      c.app h T' = (r ≫ c.app h T) ≫
        (colourPullback (prod.map z' (𝟙 (D.tuples a)))).map ((D.value a).map f) := by
  rw [Category.assoc, c.naturality, Category.assoc]

/-- **Isomorphisms of values** give natural bijections along the functors. -/
def isoAlong (hc : ∀ {d : ℕ} {a : 𝔚} (h : E d a) {T : 𝒞}, 𝒪 d T → IsIso (c.app h T))
    (M : sheafColours Y) :
    WordMaps.IsoAlong (D.maps z' M) (O.toWordValues.maps z M) J τ 𝒪 E :=
  .ofSymm (fun {_ _ T} h hT =>
      have := hc h hT
      (asIso (c.app h T)).homToEquiv)
    (fun h _ _ r f => by
      dsimp only [WordValues.maps] at r ⊢
      exact c.comp_naturality h f r)
    (fun {_ _ _} h h' i {T} _ r => by
      dsimp only [WordValues.maps] at r ⊢
      exact c.along_valueMap h h' i T r)
    fun {_ _ T} h h' _ _ r => by
      dsimp only [WordValues.maps] at r ⊢
      exact c.along_stepValue h h' T r

end Along

end WordValues.Others

end SatakeTheory.MainEquivalence

end
