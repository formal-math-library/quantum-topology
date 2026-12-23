import Canon.Lemmas.MainEquivalence.Punctured.UnimodularSolutions
import Canon.Lemmas.MainEquivalence.Zeros.ExistsZeros
import Canon.Lemmas.MainEquivalence.Zeros.UnimodularCoordinates

/-!
# The zeros of the universal section

Let `ℓ` be a line of degree `d` on a curve, and let `s` be the universal section of its members. At
a geometric point where one of the coordinates of `s` is not zero, `s` is a nonzero section of a
line of degree `d`. So it has `d` zeros.

## Main results

* `MainEquivalence.IsSectionCoordinates.map_eq_zero`
* `MainEquivalence.exists_hasZeros_unimodularMap`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsSpectral

namespace MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {ℓ v : BunPoint X (lineUnits k)}
  {m : ℓ ⟶ v} {s : SectionOfLine v.torsor} {n : ℕ} {x : Fin n → v.algebra}

/-- **Where the section is zero, so are its coordinates.** -/
theorem IsSectionCoordinates.map_eq_zero (hx : IsSectionCoordinates m s x)
    {w : BunPoint X (lineUnits k)} {g : v ⟶ w} {t : SectionOfLine w.torsor}
    (hg : g.torsor.hom ≫ s.toFun = t.toFun) (ht : (lineZero k).comap t.toFun.left = ⊥)
    (i : Fin n) : g.map (x i) = 0 := by
  have h₀ : coordinateOfMap t.toFun = 0 := by
    refine TopCat.Sheaf.eq_of_locally_eq' w.torsor.tot.left.sheaf
      (fun U : w.torsor.tot.left.affineOpens => U.1) ⊤ (fun U => homOfLE le_top)
      (iSup_affineOpens_eq_top _).ge _ _ fun U => ?_
    have h := ideal_comap_lineZero t.toFun U
    rw [ht] at h
    exact (Ideal.span_singleton_eq_bot.1 h.symm).trans (map_zero _).symm
  have e : t.toFun = (t.smul 0).toFun :=
    coordinateOfMap_injective (h₀.trans t.coordinateOfMap_smul_zero.symm)
  exact (hx.map_smul rfl hg (hg.trans e) i).trans (zero_mul _)

/-- **The universal section has zeros** at the geometric points where one of its coordinates is not
zero. -/
theorem exists_hasZeros_unimodularMap [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
    {ι : Type u} [Fintype ι] {d : ℕ} (hd : HasFibreDegree (S := (algSpec (.of k)).obj (op ℓ.algebra))
      (ℓ.torsor.associatedBundle (FDComod.character k (1 : ℤ))) d)
    (hx : IsSectionCoordinates m s x) (hι : Fintype.card ι = d)
    {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K]
    (z : (algSpec (.of k)).obj (op (.of k K)) ⟶
      (algSpec (.of k)).obj (op (.of k (UnimodularCover x)))) :
    ∃ y : ι → (_ ⟶ X), (s.pullback (X ◁ (z ≫ unimodularMap x))).HasZeros y := by
  obtain ⟨f, rfl⟩ : ∃ f, (algSpec (.of k)).map f = z := ⟨_, algSpec.fullyFaithful.map_preimage z⟩
  obtain ⟨h, hh⟩ : ∃ h : v.algebra ⟶ .of k K,
    h = CommAlgCat.ofHom (IsScalarTower.toAlgHom k v.algebra (UnimodularCover x)) ≫ f.unop :=
      ⟨_, rfl⟩
  have e : (algSpec (.of k)).map f ≫ unimodularMap x = (algSpec (.of k)).map h.op :=
    ((algSpec (.of k)).map_comp _ _).symm.trans (by rw [hh]; rfl)
  rw [e]
  let w : BunPoint X (lineUnits k) := ⟨.of k K, v.torsor.pullback (X ◁ (algSpec (.of k)).map h.op)⟩
  let g : v ⟶ w := { map := h, torsor := .ofPullback _ _ }
  have hL := (hd K _ ((algSpec (.of k)).map (m ≫ g).map.op)).of_iso
    (@asIso _ _ _ _ _ (isIso_pullbackComparison (m ≫ g).torsor (FDComod.character k (1 : ℤ))))
  obtain ⟨y, hy⟩ := SectionOfLine.exists_hasZeros_of_hasLineDegree hL
    (s.pullback (X ◁ (algSpec (.of k)).map h.op)) fun h₀ => by
      have h₁ := congrArg f.unop (UnimodularCover.sum_mul_coordinate (f := x))
      rw [map_sum, map_one] at h₁
      refine zero_ne_one ((Finset.sum_eq_zero fun i _ => ?_).symm.trans h₁)
      rw [map_mul]
      exact mul_eq_zero_of_left (congr($hh (x i)).symm.trans
        (hx.map_eq_zero (g := g) rfl h₀ i)) _
  refine ⟨y ∘ Fintype.equivFinOfCardEq hι, ?_⟩
  rw [SectionOfLine.HasZeros, graphsIdeal_comp_equiv]
  exact hy

end MainEquivalence

end
