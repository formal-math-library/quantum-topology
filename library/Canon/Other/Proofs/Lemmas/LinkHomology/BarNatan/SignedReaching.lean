import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.FilledBracket
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.FilledTargetReaching
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Isomorphisms
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Operation

/-!
# Morphisms that are signed surfaces reaching one end

Up to sign there is one morphism of each degree between crossingless arcs made of surfaces all of
whose components reach one end, such as composites of births and saddles, or of saddles and
deaths.

## Main definitions

* `UndottedCob.IsSignedReaching`.

## Main results

* `UndottedCob.IsSignedReaching.comp`, `UndottedCob.IsSignedReaching.fill`;
* `UndottedCob.IsSignedReaching.eq_or_eq_neg`.
-/

namespace Canon.BarNatan.UndottedCob

open CategoryTheory

variable {n : ℕ} {k : Type*} [CommRing k] {X Y Z : UndottedCob k n} {d e : ℤ} {side : Bool}

/-- Plus or minus an undotted surface of degree `d` whose components reach the target
(`side = true`) or the source. -/
def IsSignedReaching (side : Bool) (d : ℤ) (x : X ⟶ Y) : Prop :=
  ∃ (m : ℕ) (f : Cobordism X.smoothing Y.smoothing) (hf : f.IsUndotted),
    f.ReachesEnd side ∧ f.degree = d ∧ x = ((-1) ^ m : k) • ofCobordism f hf

/-- Composites of such morphisms are such, the degrees added. -/
theorem IsSignedReaching.comp {x : X ⟶ Y} {y : Y ⟶ Z} (hx : IsSignedReaching side d x)
    (hy : IsSignedReaching side e y) : IsSignedReaching side (d + e) (x ≫ y) := by
  obtain ⟨a, f, hf, hfr, rfl, rfl⟩ := hx
  obtain ⟨b, g, hg, hgr, rfl, rfl⟩ := hy
  refine ⟨a + b, f.comp g, hf.comp hg, hfr.comp hgr, f.degree_comp g, ?_⟩
  rw [neg_one_pow_smul_comp, ofCobordism_comp]

/-- A signed renaming cylinder is such a morphism of degree zero. -/
theorem isSignedReaching_relabel {S T : Smoothing n} (θ : S.Circle ≃ T.Circle)
    (hm : T.matching = S.matching) (m : ℕ) :
    IsSignedReaching side 0 (((-1) ^ m : k) • (relabelIso (k := k) θ hm).hom) :=
  ⟨m, Cobordism.relabel θ hm, isUndotted_relabel _ _, Cobordism.reachesEnd_relabel _ _ side,
    Cobordism.degree_relabel _ _, rfl⟩

/-- An arc diagram makes such a morphism of such morphisms. -/
theorem IsSignedReaching.fill {d l : ℕ} {m : Fin d → ℕ} (A : ArcCode m l) {R : Type*} [CommRing R]
    {X Y : ∀ i, UndottedCob R (m i)} (e : Fin d → ℤ) {x : ∀ i, X i ⟶ Y i}
    (hx : ∀ i, IsSignedReaching side (e i) (x i)) :
    IsSignedReaching side (∑ i, e i) ((A.cobFunctor R).map (x : X ⟶ Y)) := by
  choose a f hf hfr hfd hxe using hx
  refine ⟨∑ i, a i, A.fillCobordism f, A.isUndotted_fillCobordism hf,
    A.reachesEnd_fillCobordism hfr,
    (A.degree_fillCobordism f).trans (Finset.sum_congr rfl fun i _ => hfd i), ?_⟩
  obtain rfl : x = fun i => ((-1) ^ a i : R) • ofCobordism (f i) (hf i) := funext hxe
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Subtype.ext ?_
  show A.fillLocal (localRelations R) (fun i => ((-1) ^ a i : R) • localClass _ (f i)) = _
  rw [MultilinearMap.map_smul_univ, A.fillLocal_localClass]
  rfl

/-- Between arcs on one boundary curve, without circles, there is at most one of each degree up to
sign, whichever end is reached. -/
theorem IsSignedReaching.eq_or_eq_neg [IsEmpty X.smoothing.Circle]
    [IsEmpty Y.smoothing.Circle]
    (hcurve : ∀ i j : Fin n, j ∈ closureUnder X.smoothing.arc Y.smoothing.arc i) {side' : Bool}
    {x y : X ⟶ Y} (hx : IsSignedReaching side d x) (hy : IsSignedReaching side' d y) :
    x = y ∨ x = -y := by
  obtain ⟨a, f, hf, hfr, hfd, rfl⟩ := hx
  obtain ⟨b, g, hg, hgr, hgd, rfl⟩ := hy
  obtain rfl := hfr.eq_of_degree hcurve (hgr.of_isEmpty side) hf hg (hfd.trans hgd.symm)
  rcases neg_one_pow_eq_or k a with ha | ha <;> rcases neg_one_pow_eq_or k b with hb | hb <;>
    simp [ha, hb]

end Canon.BarNatan.UndottedCob
