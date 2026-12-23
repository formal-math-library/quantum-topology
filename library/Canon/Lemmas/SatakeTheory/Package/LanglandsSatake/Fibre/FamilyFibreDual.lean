import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyFibreChart

/-!
# Costalks of the dual of a family on a fibre

Let a family `M` be, near every point of a fibre `Z` over a rational point of a base of dimension
`d`, zero or the direct image of a product with the base.  Then the inverse image to `Z` of its dual
and the dual of its inverse image to `Z`, both taken after the shift by `d`, have the same costalks.
So a profile of costalks of the dual of the fibre gives the one that bounds the dual of the family
on the fibre.

## Main results

* `LanglandsSatake.nonempty_costalk_pull_dual_iso`
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits Pretriangulated DerivedGeometry Opposite
  DerivedCategory ClassicalLanglands ClassicalLanglands.ProperComparison
  SatakePackage.ClassicalLanglands.ProperComparison

namespace SatakePackage.LanglandsSatake

open SatakePackage

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)

omit [IsAlgClosed k] in
/-- Duality turns a shift round on holonomic complexes. -/
theorem nonempty_holDual_shift_iso {X : SmoothVariety k} (K : Hol.{w} X) (a b : ℤ) (h : a + b = 0) :
    Nonempty ((P.holDual X).obj (op (K⟦a⟧)) ≅ ((P.holDual X).obj (op K))⟦b⟧) := by
  obtain rfl : b = -a := by omega
  have := X.property.1
  exact ⟨(holonomicComplexes X.obj).fullyFaithfulι.preimageIso
    ((duality X.obj).mapIso (((holonomicComplexes X.obj).ι.commShiftIso a).app K).symm.op ≪≫
      (dualityShiftIso X.obj a).app (op _) ≪≫
      (((holonomicComplexes X.obj).ι.commShiftIso (-a)).app ((P.holDual X).obj (op K))).symm)⟩

omit [IsAlgClosed k] in
/-- A shift carried through a functor commuting with shifts. -/
theorem nonempty_map_shift_iso {X Y : SmoothVariety k} (f : Y ⟶ X) (A B : Hol.{w} X) (a b c : ℤ)
    (h : b + a = c) (e : (P.holPull f).obj A ≅ ((P.holPull f).obj B)⟦b⟧) :
    Nonempty ((P.holPull f).obj (A⟦a⟧) ≅ (P.holPull f).obj (B⟦c⟧)) :=
  ⟨((P.holPull f).commShiftIso a).app A ≪≫ (shiftFunctor _ a).mapIso e ≪≫
    ((shiftFunctorAdd' _ b a c h).app _).symm ≪≫ (((P.holPull f).commShiftIso c).app B).symm⟩

variable {T S Z : SmoothVariety k} (base : T ⟶ S) (i : Z ⟶ T) (z : Z ⟶ point) (s : point ⟶ S)
  (hfib : IsPullback (toSchemeHom i) (toSchemeHom z) (toSchemeHom base) (toSchemeHom s))
  (d : ℕ) [SmoothOfRelativeDimension d (toSchemeHom (toPoint S))] {M : Hol.{w} T}
  (hloc : ∀ x : point ⟶ Z, ∃ W : T.obj.left.Opens, pointImage (x ≫ i) ∈ W ∧
    (IsZero ((P.holPull (openInclusion T W)).obj M) ∨
      ∃ (T₁ V : SmoothVariety k) (ι : T₁ ⟶ restrictOpen T W) (f : T₁ ⟶ V) (K : Hol.{w} V),
        IsClosedImmersion (toSchemeHom ι) ∧
        IsPullback (toSchemeHom f) (toSchemeHom (ι ≫ openInclusion T W ≫ base))
          (toSchemeHom (toPoint V)) (toSchemeHom (toPoint S)) ∧
        Nonempty ((P.holPull (openInclusion T W)).obj M ≅
          (P.holPush ι).obj ((P.holPull f).obj K))))

include I hfib hloc in
/-- **The costalks of the dual of the family on the fibre** are those of the dual of the fibre,
both after the shift by the dimension of the base. -/
theorem nonempty_costalk_pull_dual_iso (x : point ⟶ Z) :
    Nonempty ((P.holPull x).obj (((P.holPull i).obj ((P.holDual T).obj (op M)))⟦(d : ℤ)⟧) ≅
      (P.holPull x).obj ((P.holDual Z).obj (op (((P.holPull i).obj M)⟦(d : ℤ)⟧)))) := by
  let O := I.operations
  obtain ⟨t⟩ := nonempty_holDual_shift_iso (P := P) ((P.holPull i).obj M) (d : ℤ) (-(d : ℤ))
    (by ring)
  obtain ⟨W, hx, hW⟩ := hloc x
  let U : Z.obj.left.Opens := toSchemeHom i ⁻¹ᵁ W
  obtain ⟨x', rfl⟩ := exists_lift_openInclusion (U := U) x hx
  obtain ⟨c⟩ := P.nonempty_holPullComp x' (openInclusion Z U)
  let j (n : ℤ) := (P.holPull (openInclusion Z U)).commShiftIso n
  suffices Nonempty ((P.holPull (openInclusion Z U)).obj
      (((P.holPull i).obj ((P.holDual T).obj (op M)))⟦(d : ℤ)⟧) ≅
      (P.holPull (openInclusion Z U)).obj
        (((P.holDual Z).obj (op ((P.holPull i).obj M)))⟦-(d : ℤ)⟧)) by
    obtain ⟨a⟩ := this
    exact ⟨(c.app _).symm ≪≫ (P.holPull x').mapIso a ≪≫ c.app _ ≪≫
      (P.holPull _).mapIso t.symm⟩
  obtain ⟨δ⟩ := nonempty_holDual_holPull_openInclusion_iso I Z U ((P.holPull i).obj M)
  rcases hW with h | ⟨T₁, V, ι, f, K, _, hbase, ⟨a⟩⟩
  · obtain ⟨δ'⟩ := nonempty_holDual_holPull_openInclusion_iso I T W M
    let r := restrictHom i W (toSchemeHom i ⁻¹ᵁ W) le_rfl
    obtain ⟨c₁⟩ := P.nonempty_holPullComp (openInclusion Z U) i
    obtain ⟨c₂⟩ := P.nonempty_holPullComp r (openInclusion T W)
    let e (N : Hol.{w} T) : (P.holPull (openInclusion Z U)).obj ((P.holPull i).obj N) ≅
        (P.holPull r).obj ((P.holPull (openInclusion T W)).obj N) :=
      c₁.app N ≪≫ (eqToIso (congrArg P.holPull (restrictHom_comp i W _ le_rfl).symm)).app _ ≪≫
        (c₂.app N).symm
    have h₁ : IsZero ((P.holPull (openInclusion Z U)).obj ((P.holPull i).obj M)) :=
      ((P.holPull r).map_isZero h).of_iso (e M)
    have h₂ : IsZero ((P.holPull (openInclusion Z U)).obj
        ((P.holPull i).obj ((P.holDual T).obj (op M)))) :=
      ((P.holPull r).map_isZero (((P.holDual _).map_isZero h.op).of_iso δ'.symm)).of_iso (e _)
    exact ⟨(((shiftFunctor _ (d : ℤ)).map_isZero h₂).of_iso ((j (d : ℤ)).app _)).iso
      (((shiftFunctor _ (-(d : ℤ))).map_isZero
        (((P.holDual _).map_isZero h₁.op).of_iso δ.symm)).of_iso ((j (-(d : ℤ))).app _))⟩
  · have : SmoothOfRelativeDimension d f.hom.left :=
      (smoothOfRelativeDimension_isStableUnderBaseChange (n := d)).of_isPullback hbase.flip ‹_›
    obtain ⟨g, ι₀, hgf, _, hsq⟩ := exists_fibre_chart W ι f base hbase i z s hfib
    obtain ⟨e₁⟩ := nonempty_pull_fibre_iso I W ι f i g ι₀ hgf hsq K a
    obtain ⟨e₂⟩ := nonempty_pull_fibre_dual_iso I W ι f i g ι₀ hgf hsq K a d
    obtain ⟨γ⟩ := I.closedDual ι₀ ‹_›
    let B : Hol.{w} Z := (P.holDual Z).obj (op ((P.holPull i).obj M))
    have u : (P.holPush ι₀).obj ((P.holDual V).obj (op K)) ≅
        (P.holPull (openInclusion Z U)).obj B :=
      γ.app (op K) ≪≫ (P.holDual (restrictOpen Z U)).mapIso e₁.op ≪≫ δ
    let c₀ := ((P.holPush ι₀).commShiftIso (-(2 * (d : ℤ)))).app ((P.holDual V).obj (op K))
    let w := (shiftFunctor (Hol.{w} (restrictOpen Z U)) (-(2 * (d : ℤ)))).mapIso u
    have e₃ := e₂ ≪≫ c₀ ≪≫ w
    exact nonempty_map_shift_iso (P := P) (openInclusion Z U)
      ((P.holPull i).obj ((P.holDual T).obj (op M))) B (d : ℤ) (-(2 * (d : ℤ))) (-(d : ℤ))
      (by ring) e₃

end SatakePackage.LanglandsSatake

end
