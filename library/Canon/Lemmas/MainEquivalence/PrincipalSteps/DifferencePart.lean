import Canon.Lemmas.LanglandsTheory.Kashiwara.OfEquations
import Canon.Lemmas.MainEquivalence.Truncation.OpenParts

/-!
# Differences of open parts

The points of one open part of a prestack in groupoids that avoid another open part are those of a
locally closed part.  Over an algebraically closed field, functions on a chart have no common zero
on it if they have none at its points over the ground field.

## Main definitions and results

* `DerivedGeometry.ClassicalPrestack.differencePart`: the locally closed part.
* `DerivedGeometry.ClassicalPrestack.map_eq_top_of_differencePart`
-/

noncomputable section

universe u

open CategoryTheory LanglandsTheory.Kashiwara

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [Field k] {X : ClassicalPrestack k} (U V : ObjectProperty X.obj)

/-- The points of `V` none of whose images over a non-zero algebra lies in `U`. -/
def differencePart : ObjectProperty X.obj := fun a => a ∈ avoiding X {a | U a} ∧ V a

variable {U V}

theorem differencePart_of_hom (hV : ∀ {a b : X.obj}, (a ⟶ b) → V a → V b) {a b : X.obj}
    (f : a ⟶ b) (h : differencePart U V a) : differencePart U V b :=
  ⟨fun c g hc => h.1 c (f ≫ g) hc, hV f h.2⟩

/-- **Functions without common zero at the points over the ground field** of a locally closed part
have no common zero on it. -/
theorem map_eq_top_of_differencePart [IsAlgClosed k] (hU : X.IsOpenPart U) (hV : X.IsOpenPart V)
    {y : X.obj} [Algebra.FiniteType k (X.p.obj y)] {I : Ideal (X.p.obj y)}
    (h : ∀ (z : X.obj) (g : y ⟶ z), Function.Bijective (algebraMap k (X.p.obj z)) → V z → ¬U z →
      I.map (X.p.map g).hom = ⊤) {z : X.obj} (g : y ⟶ z) (hz : differencePart U V z) :
    I.map (X.p.map g).hom = ⊤ := by
  obtain ⟨J, hJ⟩ := hV.exists_ideal y
  obtain ⟨K, hK⟩ := hU.exists_ideal y
  have h₁ := map_eq_top_of_forall_point (I := K ⊔ I) (J := J) (fun x f hx hJx => by
    rw [Ideal.map_sup]
    by_cases hUx : U x
    · rw [(hK x f).1 hUx, top_sup_eq]
    · rw [h x f hx ((hJ x f).2 hJx) hUx, sup_top_eq]) g ((hJ z g).1 hz.2)
  have h₂ : K.map (X.p.map g).hom ≤ (I.map (X.p.map g).hom).radical := by
    refine (Ideal.map_le_iff_le_comap.2 fun r hr => ?_).trans (Ideal.radical_mono bot_le)
    let B := Localization.Away ((X.p.map g).hom r)
    obtain ⟨c, n, e, hn⟩ := X.exists_lift_iso z
      (CommAlgCat.ofHom (IsScalarTower.toAlgHom k (X.p.obj z) B))
    by_contra hr'
    have : Nontrivial B := not_subsingleton_iff_nontrivial.1 fun h =>
      hr' ((IsLocalization.subsingleton_iff (M := Submonoid.powers _)).1 h)
    refine hz.1 c n (CommAlgCat.algEquivOfIso e).injective.nontrivial ((hK c (g ≫ n)).2 ?_)
    refine Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hr) ?_
    rw [X.p.map_comp, hn]
    exact (IsLocalization.Away.algebraMap_isUnit (S := B) ((X.p.map g).hom r)).map
      e.hom.hom.toRingHom
  refine Ideal.radical_eq_top.1 (eq_top_iff.2 (h₁.ge.trans ?_))
  rw [Ideal.map_sup]
  exact sup_le h₂ Ideal.le_radical

end DerivedGeometry.ClassicalPrestack

end
