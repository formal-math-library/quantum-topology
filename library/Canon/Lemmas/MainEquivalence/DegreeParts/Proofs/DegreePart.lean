import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.ForgetPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.PartRestriction
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.DeterminedAt

/-!
# Parts of the functions on a family, by degree

Let `f : Y' ⟶ Y` and `p : Y ⟶ D` be maps of prestacks and `ℓ` the class of a line bundle on `Y`.
The part of degree `ℓ` of the functions on `Y'` is the universal arrow to them from a tensor product
of the line bundle with a sheaf from `D`.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3.

## Main definitions

* `MainEquivalence.IsDegreePart f p ℓ w`: the arrow `w : f^* c ⟶ O` is the part of degree `ℓ`.
* `MainEquivalence.pullFunctions`: the pullback of an arrow `f^* c ⟶ O` in a square.

## Main results

* `MainEquivalence.IsDegreePart.pull`: squares that keep pushforwards.
* `MainEquivalence.IsDegreePart.of_bijective`: maps over the base.
* `MainEquivalence.IsDegreePart.of_pull`, `MainEquivalence.exists_pullFunctions`: equivalences.
-/

universe u

open CategoryTheory Opposite DerivedGeometry DerivedGeometry.Prestack SatakeTheory SatakeTheory.Tori
  SatakeTheory.CoarseFunctor

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {Y' Y D Y₀' Y₀ : Prestack k} (f : Y' ⟶ Y) (p : Y ⟶ D)
  (ℓ : SheafClasses Y) {c : qcohHo.obj (op Y)}

/-- The arrow `w : f^* c ⟶ O` is **the part of degree `ℓ`** of the functions on `Y'`: `c` is the
tensor product of a sheaf of class `ℓ` with a sheaf from `D`, and all arrows to the functions from
such tensor products factor uniquely through `w`. -/
def IsDegreePart (w : (sheafPullback f).obj c ⟶ unitSheaf Y') : Prop :=
  ∃ (M : qcohHo.obj (op D)) (i : (sheafPullback p ⋙ tensorClass ℓ).obj M ≅ c),
    ∀ N, Function.Bijective fun x : N ⟶ M =>
      (sheafPullback f).map ((sheafPullback p ⋙ tensorClass ℓ).map x ≫ i.hom) ≫ w

variable {f} {t' : Y₀' ⟶ Y'} {f₀ : Y₀' ⟶ Y₀} {t : Y₀ ⟶ Y}

/-- The pullback of an arrow `f^* c ⟶ O` along a map `t` that a map `t'` lifts. -/
def pullFunctions (sq : t' ≫ f = f₀ ≫ t) (w : (sheafPullback f).obj c ⟶ unitSheaf Y') :
    (sheafPullback f₀).obj ((sheafPullback t).obj c) ⟶ unitSheaf Y₀' :=
  eqToHom (Functor.congr_obj (sheafPullback_square sq) c).symm ≫ (sheafPullback t').map w ≫
    eqToHom (sheafPullback_unitSheaf t')

theorem pullFunctions_comp (sq : t' ≫ f = f₀ ≫ t) {c' : qcohHo.obj (op Y)} (x : c' ⟶ c)
    (w : (sheafPullback f).obj c ⟶ unitSheaf Y') :
    pullFunctions sq ((sheafPullback f).map x ≫ w) =
      (sheafPullback f₀).map ((sheafPullback t).map x) ≫ pullFunctions sq w := by
  have h := Functor.congr_hom (sheafPullback_square sq) x
  simp only [Functor.comp_map] at h
  simp [pullFunctions, h]

variable {p ℓ} {w : (sheafPullback f).obj c ⟶ unitSheaf Y'}

/-- Parts are kept by isomorphisms. -/
theorem IsDegreePart.of_iso (hw : IsDegreePart f p ℓ w) {c' : qcohHo.obj (op Y)} (j : c' ≅ c) :
    IsDegreePart f p ℓ ((sheafPullback f).map j.hom ≫ w) := by
  obtain ⟨M, i, hi⟩ := hw
  exact ⟨M, i ≪≫ j.symm, fun N => by simpa using hi N⟩

variable {D₀ : Prestack k} {p₀ : Y₀ ⟶ D₀} {s : D₀ ⟶ D} (sq : t' ≫ f = f₀ ≫ t)
  (sq' : t ≫ p = p₀ ≫ s)

/-- **Parts are kept in squares** that keep pushforwards. -/
theorem IsDegreePart.pull (hw : IsDegreePart f p ℓ w) (hℓ : ℓ ∈ dualisableClasses Y)
    {b : qcohHo.obj (op Y)} {β : (sheafPullback f).obj b ⟶ unitSheaf Y'}
    (hβ : ∀ N, Function.Bijective fun x : N ⟶ b => (sheafPullback f).map x ≫ β)
    (h : KeepsCounits (eqToIso (sheafPullback_square sq)) (unitSheaf Y'))
    (h' : ∀ V, KeepsCounits (eqToIso (sheafPullback_square sq')) V) :
    IsDegreePart f₀ p₀ (pullbackClass t ℓ) (pullFunctions sq w) := by
  obtain ⟨M, i, hi⟩ := hw
  obtain ⟨ℓ', -, θ, hθ⟩ := exists_keepsCouniversal_twist hℓ (sheafPullback_square sq')
  exact ⟨_, _, bijective_of_squares θ hβ h (hθ b (h' _)) i hi
    (eqToIso (sheafPullback_unitSheaf t'))⟩

/-- **Parts are kept by maps over the base** that are bijective on arrows to the functions. -/
theorem IsDegreePart.of_bijective {p₀ : Y₀ ⟶ D} (hp : t ≫ p = p₀) (hw : IsDegreePart f p ℓ w)
    (h : ∀ N, Function.Bijective fun y : (sheafPullback f).obj ((sheafPullback p ⋙
      tensorClass ℓ).obj N) ⟶ unitSheaf Y' => (sheafPullback t').map y) :
    IsDegreePart f₀ p₀ (pullbackClass t ℓ) (pullFunctions sq w) := by
  obtain ⟨M, i, hi⟩ := hw
  obtain ⟨κ⟩ := nonempty_tensorClass_comp_sheafPullback_iso t ℓ
  exact ⟨_, _, bijective_of_bijective_map (Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (sheafPullback p) κ ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (eqToIso ((sheafPullback_comp t p).symm.trans
        (congrArg sheafPullback hp))) _) (sheafPullback_square sq) h i hi
          (eqToIso (sheafPullback_unitSheaf t'))⟩

section Equivalences

variable [(sheafPullback t).IsEquivalence] [(sheafPullback t').IsEquivalence]

include sq' in
/-- Equivalences reflect parts. -/
theorem IsDegreePart.of_pull [(sheafPullback s).IsEquivalence]
    (hw : IsDegreePart f₀ p₀ (pullbackClass t ℓ) (pullFunctions sq w)) : IsDegreePart f p ℓ w := by
  obtain ⟨M, i, hi⟩ := hw
  obtain ⟨κ⟩ := nonempty_tensorClass_comp_sheafPullback_iso t ℓ
  exact exists_bijective_of_equivalences (Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (sheafPullback p) κ ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (eqToIso (sheafPullback_square sq')) _ ≪≫ Functor.associator _ _ _)
        (sheafPullback_square sq) (eqToIso (sheafPullback_unitSheaf t')) i hi

/-- Along equivalences all arrows to the functions are pullbacks. -/
theorem exists_pullFunctions {c₀ : qcohHo.obj (op Y₀)}
    (w₀ : (sheafPullback f₀).obj c₀ ⟶ unitSheaf Y₀') :
    ∃ (c : qcohHo.obj (op Y)) (w : (sheafPullback f).obj c ⟶ unitSheaf Y')
      (j : c₀ ≅ (sheafPullback t).obj c),
        w₀ = (sheafPullback f₀).map j.hom ≫ pullFunctions sq w := by
  let j := (sheafPullback t).objObjPreimageIso c₀
  let e := Functor.congr_obj (sheafPullback_square sq) ((sheafPullback t).objPreimage c₀)
  refine ⟨_, (sheafPullback t').preimage (eqToHom e ≫ (sheafPullback f₀).map j.hom ≫ w₀ ≫
    eqToHom (sheafPullback_unitSheaf t').symm), j.symm, ?_⟩
  simp [pullFunctions]

end Equivalences

end MainEquivalence
