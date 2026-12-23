import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.CoordinateCofibres
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.Coordinates
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PolarColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.UnitCoordinates

/-!
# Coordinates of sections with poles at a point

Let `C` be colours with poles at a point, `V` a representation with a basis and `n` a bound.  The
coefficients of degrees from `-n` to `n - 1` of the sections of the bundle of `V` with poles of
order at most `n` are the coordinates of a family.  If an object has no maps from a member of the
family, then the coefficients that the member does not remove are a chart for it.  If the colours
and the coefficients are values of a triangulated functor, then so are the members.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.chartDegrees`: the degrees that are not coordinates of a chart.
* `SatakeTheory.CoarseFunctor.PolarColours.exists_coordinateFamily`: the family.
* `SatakeTheory.CoarseFunctor.exists_iso_obj_of_distinguished`: members as values of a functor.
-/

universe w v u

open CategoryTheory Limits MonoidalCategory Pretriangulated

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- The degrees that are not coordinates of the chart of a set of coefficients: those from `n` on
and those in the set. -/
def chartDegrees {d n : ℕ} (I : Finset (Fin d × Set.Ico (-n : ℤ) n)) (i : Fin d) : Set ℤ :=
  {m | (n : ℤ) ≤ m ∨ ∃ h, (i, ⟨m, h⟩) ∈ I}

variable {D : Type v} [Category.{w} D] [HasShift D ℤ] [HasZeroObject D] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- **Cofibres of coefficients are values of a triangulated functor** if the coefficients are. -/
theorem exists_iso_obj_of_distinguished {A : Type*} [Category* A] [HasShift A ℤ] [HasZeroObject A]
    [Preadditive A] [∀ n : ℤ, (shiftFunctor A n).Additive] [Pretriangulated A] {L : A ⥤ D}
    [L.CommShift ℤ] [L.IsTriangulated] {U : D} {a b c : A} (e : U ≅ L.obj a) {ι : Type} [Finite ι]
    {v : ι → (a ⟶ b)} {q : b ⟶ c} {ε : c ⟶ (⨁ fun _ : ι => a)⟦(1 : ℤ)⟧}
    (hA : Triangle.mk (biproduct.desc v) q ε ∈ distTriang A) {K : D} {p : L.obj b ⟶ K}
    {δ : K ⟶ (⨁ fun _ : ι => U)⟦(1 : ℤ)⟧}
    (hD : Triangle.mk (biproduct.desc fun i => e.hom ≫ L.map (v i)) p δ ∈ distTriang D) :
    ∃ i : L.obj c ≅ K, L.map q ≫ i.hom = p := by
  let g : L.obj (⨁ fun _ : ι => a) ≅ ⨁ fun _ : ι => U :=
    L.mapBiproduct _ ≪≫ biproduct.mapIso fun _ => e.symm
  have hg : g.inv ≫ L.map (biproduct.desc v) = biproduct.desc fun i => e.hom ≫ L.map (v i) := by
    refine biproduct.hom_ext' _ _ fun i => ?_
    have h : biproduct.ι (fun _ : ι => U) i ≫ g.inv =
        e.hom ≫ L.map (biproduct.ι (fun _ : ι => a) i) :=
      (biproduct.ι_map_assoc (fun _ : ι => e.hom) i _).trans
        (congrArg (e.hom ≫ ·) (biproduct.ι_desc _ i))
    rw [reassoc_of% h, ← L.map_comp, biproduct.ι_desc, biproduct.ι_desc]
  let T := isoTriangleOfIso₁₂ _ _ (L.map_distinguished _ hA) hD g (Iso.refl _)
    ((Category.comp_id _).trans ((Iso.inv_comp_eq _).1 hg))
  exact ⟨Triangle.π₃.mapIso T, T.hom.comm₂.trans (Category.id_comp p)⟩

namespace PolarColours

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [MonoidalCategory D] [Linear k D]
  (C : PolarColours k H D) {d : ℕ} {V : FDComod.{u, u} k H} (b : Module.Basis (Fin d) k V) (n : ℕ)

/-- **The family of the coefficients** of degrees from `-n` to `n - 1`. -/
theorem exists_coordinateFamily [IsTriangulated D] :
    ∃ (F : CoordinateFamily D (Fin d × Set.Ico (-n : ℤ) n)) (p : ∀ I, C.obj V n ⟶ F.obj I),
      IsIso (p Finset.univ) ∧ (∀ (I J) (h : I ⊆ J), p J ≫ F.res h = p I) ∧
      (∀ (I i) (h : i ∈ I), C.coef V n i.2 (b.coord i.1) ≫ p I = F.coeff h) ∧
      (∀ I, ∃ δ, Triangle.mk (biproduct.desc fun i : {i // i ∉ I} =>
        C.coef V n i.1.2 (b.coord i.1.1)) (p I) δ ∈ distTriang D) ∧
      ∀ I, (∀ f : (𝟙_ D)⟦(1 : ℤ)⟧ ⟶ F.obj I, f = 0) → F.res (Finset.Subset.refl I) = 𝟙 _ ∧
        ∀ (J K) (h : I ⊆ J) (h' : J ⊆ K), F.res h' ≫ F.res h = F.res (h.trans h') := by
  obtain ⟨F, p, h₁, h₂, h₃, h₄⟩ := CoarseFunctor.exists_coordinateFamily
    fun i : Fin d × Set.Ico (-n : ℤ) n => C.coef V n i.2 (b.coord i.1)
  obtain ⟨δ, hδ⟩ := h₃ Finset.univ
  have : IsEmpty {i : Fin d × Set.Ico (-n : ℤ) n // i ∉ Finset.univ} :=
    ⟨fun i => i.2 (Finset.mem_univ _)⟩
  exact ⟨F, p, (Triangle.isZero₁_iff_isIso₂ _ hδ).1 ((IsZero.iff_id_eq_zero _).2
    (biproduct.hom_ext _ _ fun i => isEmptyElim i)), h₁, h₂, h₃, h₄⟩

variable [BraidedCategory D] [MonoidalClosed D] [MonoidalPreadditive D] [MonoidalLinear k D]
  [∀ M : D, (tensorRight M).CommShift ℤ] [∀ M : D, (tensorRight M).IsTriangulated]

end PolarColours

end SatakeTheory.CoarseFunctor

end
