import Canon.Lemmas.MainEquivalence.Zeros.OrderedZeros
import Canon.MainEquivalence.UniversalSection

/-!
# The coordinates of a section with zeros

The sections of the members of a line on a curve are the points of a vector bundle. A section that
has zeros is not zero on any fibre, so its coordinates have no common zero.

## Main results

* `MainEquivalence.IsSectionCoordinates.span_eq_top`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsTheory.BunPicard

namespace MainEquivalence

/-- The multiple of a section by zero is zero. -/
theorem SectionOfLine.coordinateOfMap_smul_zero {k : Type u} [Field k]
    {X : Over (Spec (CommRingCat.of k))} {w : BunPoint X (lineUnits k)}
    (t : SectionOfLine w.torsor) : coordinateOfMap (t.smul 0).toFun = 0 := by
  have h : coordinateOfMap (lineFunction (0 : w.algebra)) = 0 := by
    refine (coordinateOfMap_algHomEquivSpec_comp (AddMonoidAlgebra.lift k w.algebra ℕ
      (powersHom _ 0)) (f := 𝟙 _) rfl).trans ((congrArg _ ?_).trans (map_zero _))
    simp
  refine (coordinateOfMap_mul _ _).trans ?_
  rw [coordinateOfMap_comp, coordinateOfMap_comp, h, map_zero, map_zero, zero_mul]

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {ι : Type*} [Fintype ι]

/-- **A section with zeros has coordinates without common zero.** -/
theorem IsSectionCoordinates.span_eq_top {ℓ v w : BunPoint X (lineUnits k)} {m : ℓ ⟶ v}
    {s : SectionOfLine v.torsor} (hs : IsUniversalSection m s) {n : ℕ} {x : Fin n → v.algebra}
    (hx : IsSectionCoordinates m s x) {g : v ⟶ w} {t : SectionOfLine w.torsor}
    (hg : g.torsor.hom ≫ s.toFun = t.toFun)
    {y : ι → ((algSpec (.of k)).obj (op w.algebra) ⟶ X)} (ht : t.HasZeros y) :
    Ideal.span (Set.range fun i => g.map (x i)) = ⊤ := by
  by_contra h
  obtain ⟨𝔪, hm, hle⟩ := Ideal.exists_le_maximal _ h
  let π : w.algebra ⟶ .of k (w.algebra ⧸ 𝔪) := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k 𝔪)
  let w' : BunPoint X (lineUnits k) := ⟨_, w.torsor.pullback (X ◁ (algSpec (.of k)).map π.op)⟩
  let r : w ⟶ w' := { map := π, torsor := .ofPullback _ _ }
  let t' : SectionOfLine w'.torsor := t.pullback (X ◁ (algSpec (.of k)).map π.op)
  have hf : (g ≫ r).torsor.hom ≫ s.toFun = t'.toFun :=
    (Category.assoc _ _ _).trans (congrArg (r.torsor.hom ≫ ·) hg)
  obtain ⟨f, ⟨h₁, h₂⟩, -⟩ := hs (m ≫ g ≫ r) (t'.smul 0)
  have h0 (i) : (g ≫ r).map (x i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.subset_span ⟨i, rfl⟩))
  have h0' (i) : f.map (x i) = 0 := (hx.map_smul h₁.symm hf h₂ i).trans (zero_mul _)
  have e : f.map = (g ≫ r).map := (hx.isFreeExtension _ (m.map ≫ (g ≫ r).map) 0).unique
    ⟨congrArg BunPoint.Hom.map h₁, h0'⟩ ⟨rfl, h0⟩
  have e' : f = g ≫ r := BunPoint.Hom.ext e (m.torsor.isPullback.hom_ext
    (congrArg (fun q : ℓ ⟶ w' => q.torsor.hom) h₁) (by
      rw [f.torsor.isPullback.w, (g ≫ r).torsor.isPullback.w, e]))
  have hz : t'.toFun = (t'.smul 0).toFun := by rw [← hf, ← h₂, e']
  have hc : coordinateOfMap t'.toFun = 0 := hz ▸ t'.coordinateOfMap_smul_zero
  have hy : t'.HasZeros _ := ht.pullback ((algSpec (.of k)).map π.op)
  have hb : (lineZero k).comap t'.toFun.left = ⊥ := by
    ext1
    funext U
    rw [ideal_comap_lineZero, hc, map_zero]
    simp
  have := w'.torsor.flat
  have := w'.torsor.surjective
  have hJ := Scheme.IdealSheafData.eq_of_comap_eq w'.torsor.proj.left
    (hy.trans (hb.trans (Scheme.IdealSheafData.comap_bot _).symm))
  have : ConnectedSpace X.left := IsSmoothProjectiveCurve.connectedSpace X.hom
  have : Surjective X.hom := ⟨Function.surjective_to_subsingleton _⟩
  have : Nontrivial (w.algebra ⧸ 𝔪) := Ideal.Quotient.nontrivial_iff.2 hm.ne_top
  have : Nonempty (X ⊗ (algSpec (.of k)).obj (op w'.algebra)).left :=
    let ⟨z, _⟩ := (Limits.pullback.snd X.hom ((algSpec (.of k)).obj (op w'.algebra)).hom).surjective
      (Classical.arbitrary (PrimeSpectrum (w.algebra ⧸ 𝔪)))
    ⟨z⟩
  exact graphsIdeal_ne_bot (_ ∘ (Fintype.equivFin ι).symm) ((graphsIdeal_comp_equiv _ _).trans hJ)

end MainEquivalence

end
