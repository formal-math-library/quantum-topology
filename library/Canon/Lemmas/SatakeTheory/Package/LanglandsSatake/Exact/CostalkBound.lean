import Canon.Lemmas.LanglandsSatake.Exact.CostalkStratum
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.CostalkGeneric
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.CostalkPoints
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.DirectImageBound

/-!
# Lower bounds from costalks

Let the costalks of a holonomic complex vanish at the rational points outside finitely many sets
`T i` with closures of dimension at most `d i`, and be in degrees at least `c i` on `T i`.  Then
the complex is in degrees at least `m` when `m ≤ c i - d i`, and its de Rham cohomology is in
degrees at least `m` when `m ≤ c i - 2 * d i`.

The proof is by Noetherian induction on the closure of the points with non-zero costalk: on a
smooth affine piece of it the restriction is in degrees at least `c i - n`, `n` its dimension, and
the difference with the direct image of this restriction lives on a smaller closed set.

## Main results

* `LanglandsSatake.isGE_of_costalk`
* `LanglandsSatake.isGE_push_point_of_costalk`
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits Pretriangulated DerivedGeometry TopologicalSpace

open ClassicalLanglands ClassicalLanglands.ProperComparison
  SatakePackage.ClassicalLanglands.ProperComparison DerivedCategory

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- A zero holonomic complex is in every range of degrees. -/
theorem isGE_obj_of_isZero {Z : SmoothVariety k} {A : Hol.{w} Z} (h : IsZero A) (m : ℤ) :
    A.obj.IsGE m :=
  (isGE_iff _ _).2 fun i _ =>
    (homologyFunctor _ i).map_isZero ((holonomicComplexes Z.obj).ι.map_isZero h)

/-- If `C` completes `K ⟶ L` to a triangle, `K` is in degrees at least `m` when `L` is and `C` is
in degrees at least `m - 1`. -/
theorem isGE_obj₁_of_triangle {Z : SmoothVariety k} {K L C : Hol.{w} Z} {f : K ⟶ L} {g : L ⟶ C}
    {h : C ⟶ K⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang _) {m : ℤ} (hL : L.obj.IsGE m)
    (hC : C.obj.IsGE (m - 1)) : K.obj.IsGE m := by
  refine isGE_obj₂ (inv_rot_of_distTriang _
    ((holonomicComplexes Z.obj).ι.map_distinguished _ hT)) m ?_ hL
  have : TStructure.t.IsGE C.obj (m - 1) := hC
  exact TStructure.t.isGE_shift C.obj (m - 1) (-1) m (by omega)

/-- `isGE_obj₁_of_triangle` after a triangulated functor. -/
theorem isGE_obj₁_of_triangle_map {Y Z : SmoothVariety k} (F : Hol.{w} Y ⥤ Hol.{w} Z)
    [F.CommShift ℤ] [F.IsTriangulated] {K L C : Hol.{w} Y} {f : K ⟶ L} {g : L ⟶ C}
    {h : C ⟶ K⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang _) {m : ℤ}
    (hL : (F.obj L).obj.IsGE m) (hC : (F.obj C).obj.IsGE (m - 1)) : (F.obj K).obj.IsGE m :=
  isGE_obj₁_of_triangle (F.map_distinguished _ hT) hL hC

/-- A complex in degrees at least `m` is in degrees at least any smaller number. -/
theorem isGE_obj_of_le {Z : SmoothVariety k} {K : Hol.{w} Z} {m n : ℤ} (h : K.obj.IsGE n)
    (hmn : m ≤ n) : K.obj.IsGE m :=
  TStructure.t.isGE_of_ge K.obj m n hmn

/-- The shift of a complex in degrees at least `m`. -/
theorem isGE_obj_shift {Z : SmoothVariety k} {K : Hol.{w} Z} {m : ℤ} (h : K.obj.IsGE m) :
    (K⟦(1 : ℤ)⟧).obj.IsGE (m - 1) := by
  have : TStructure.t.IsGE K.obj m := h
  exact @Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ TStructure.t _ _
    (((holonomicComplexes Z.obj).ι.commShiftIso (1 : ℤ)).app K).symm (m - 1)
    (TStructure.t.isGE_shift K.obj m 1 (m - 1) (by omega))

variable [IsAlgClosed k] (P : HolonomicPreservation.{w} k) (I : HolonomicInputs P)
  {X : SmoothVariety k} {ι : Type*} [Finite ι]

include I in
omit [Finite ι] in
/-- The cohomology of the direct image of a complex from a smooth variety of dimension `n`, by way
of another variety. -/
theorem isGE_push_toPoint_of_iso {S W : SmoothVariety k} (i : S ⟶ W) (j : W ⟶ X) {N : Hol.{w} S}
    {A : Hol.{w} W} (e : (P.holPush i).obj N ≅ A) {n : ℕ}
    (hS : SmoothOfRelativeDimension n (toSchemeHom (toPoint S))) {c : ℤ} (hN : N.obj.IsGE c) :
    ((P.holPush (toPoint X)).obj ((P.holPush j).obj A)).obj.IsGE (c - n) := by
  obtain ⟨e₁⟩ := I.operations.nonempty_pushComp_eq j (toPoint X) (eq_toPoint (j ≫ toPoint X))
  obtain ⟨e₂⟩ := I.operations.nonempty_pushComp_eq i (toPoint W) (eq_toPoint (i ≫ toPoint W))
  exact isGE_obj_of_iso ((e₂.app N).symm ≪≫ (P.holPush (toPoint W)).mapIso e ≪≫ (e₁.app A).symm)
    (isGE_holPush_of_smooth P I (toPoint S) n N hN)

section

variable (T : ι → Set X.obj.left) (d : ι → ℕ)

/-- The costalks of `K` are zero outside the parts of `T i` in the closed set `Z`, and there in
degrees at least `c i`. -/
def CostalkBoundedOn (Z : Closeds X.obj.left) (K : Hol.{w} X) (c : ι → ℤ) : Prop :=
  ∀ x : point ⟶ X, IsZero ((P.holPull x).obj K) ∨
    ∃ i, pointImage x ∈ Z ∧ pointImage x ∈ T i ∧ ((P.holPull x).obj K).obj.IsGE (c i)

include I in
/-- Both lower bounds, by induction on the closed set carrying the costalks. -/
theorem isGE_and_isGE_push_of_costalkBoundedOn
    (hT : ∀ i, topologicalKrullDim (closure (T i)) ≤ d i) (Z : Closeds X.obj.left) :
    ∀ (K : Hol.{w} X) (c : ι → ℤ), CostalkBoundedOn P T Z K c →
      (∀ m, (∀ i, m ≤ c i - d i) → K.obj.IsGE m) ∧
        ∀ m, (∀ i, m ≤ c i - 2 * d i) → ((P.holPush (toPoint X)).obj K).obj.IsGE m :=
            zeta% reduceProj% clean% by
  have : IsLocallyNoetherian X.obj.left := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
  have : CompactSpace X.obj.left := compactSpace_of_quasiCompact X.obj
  have : IsNoetherian X.obj.left := { }
  induction Z using WellFoundedLT.induction with
  | _ Z ih =>
    intro K c hK
    let B : ι → Set X.obj.left := fun i => {z | ∃ x : point ⟶ X, pointImage x = z ∧ z ∈ Z ∧
      z ∈ T i ∧ ¬ IsZero ((P.holPull x).obj K) ∧ ((P.holPull x).obj K).obj.IsGE (c i)}
    have hBZ : (⋃ i, B i) ⊆ Z :=
      Set.iUnion_subset fun i z ⟨_, _, hz, _⟩ => hz
    have hK' : CostalkBoundedOn P T (Closeds.closure (⋃ i, B i)) K c := fun x => by
      by_cases hx : IsZero ((P.holPull x).obj K)
      · exact Or.inl hx
      · obtain ⟨i, hxZ, hxT, h⟩ := (hK x).resolve_left hx
        exact Or.inr ⟨i, subset_closure (Set.mem_iUnion.2 ⟨i, x, rfl, hxZ, hxT, hx, h⟩), hxT, h⟩
    by_cases hZ : Closeds.closure (⋃ i, B i) = Z
    swap
    · exact ih _ (lt_of_le_of_ne (closure_minimal hBZ Z.isClosed) hZ) K c hK'
    rcases Set.eq_empty_or_nonempty (Z : Set X.obj.left) with hne | hne
    · have hK0 : IsZero K := isZero_of_isZero_pull P fun x => by
        rcases hK x with h | ⟨i, hxZ, -, -⟩
        · exact h
        · exact absurd (hne.le hxZ) (Set.notMem_empty _)
      exact ⟨fun m _ => isGE_obj_of_isZero hK0 m,
        fun m _ => isGE_obj_of_isZero ((P.holPush (toPoint X)).map_isZero hK0) m⟩
    obtain ⟨S₀, l₀, U, i, n, hl₀, hirr, hrange, hn, hli, hnd⟩ :=
      exists_smooth_stratum Z hne B (congrArg SetLike.coe hZ).symm
    have hsub : closure (B i) ⊆ closure (T i) :=
      closure_mono fun _ ⟨_, _, _, hz, _⟩ => hz
    have hnd' : n ≤ d i := Nat.cast_le.1 ((hnd.trans
      (Topology.IsEmbedding.inclusion hsub).isInducing.topologicalKrullDim_le).trans (hT i))
    let N₀ := (P.holPull l₀).obj K
    obtain ⟨V, hVne, hV⟩ := exists_open_subsingleton_stalk_homology P hn N₀ (c i) fun V hVne => by
      obtain ⟨s, hs⟩ := hVne
      obtain ⟨V', hV', hVV'⟩ := (toSchemeHom l₀).isEmbedding.isInducing.isOpen_iff.1 V.isOpen
      have hsV' : toSchemeHom l₀ s ∈ V' ∩ (U : Set X.obj.left) :=
        ⟨hVV'.ge hs, (hrange.le ⟨s, rfl⟩).2⟩
      obtain ⟨_, ⟨hzV, hzU⟩, x, rfl, hxZ, -, -, hx⟩ :=
        mem_closure_iff.1 (hli ⟨s, rfl⟩) _ (hV'.inter U.isOpen) hsV'
      obtain ⟨x', rfl⟩ := exists_comp_of_mem_range l₀ x (hrange.ge ⟨hxZ, hzU⟩)
      obtain ⟨e⟩ := P.nonempty_holPullComp x' l₀
      exact ⟨x', hVV'.le hzV, isGE_obj_of_iso (e.app K).symm hx⟩
    -- a smaller affine piece
    obtain ⟨s, hs⟩ := hVne
    obtain ⟨V', hV', hVV'⟩ := (toSchemeHom l₀).isEmbedding.isInducing.isOpen_iff.1 V.isOpen
    have hsV' : toSchemeHom l₀ s ∈ V' ∩ (U : Set X.obj.left) :=
      ⟨hVV'.ge hs, (hrange.le ⟨s, rfl⟩).2⟩
    obtain ⟨_, ⟨(W : X.obj.left.Opens), hW, rfl⟩, hsW, hWV⟩ :=
      X.obj.left.isBasis_affineOpens.exists_subset_of_mem_open hsV' (hV'.inter U.isOpen)
    let u := openInclusion S₀ (toSchemeHom l₀ ⁻¹ᵁ W)
    let ii := restrictHom l₀ W _ le_rfl
    have hsq : ii ≫ openInclusion X W = u ≫ l₀ := restrictHom_comp l₀ W _ le_rfl
    have hrangeii : Set.range (toSchemeHom ii) = W.ι ⁻¹' (Z : Set X.obj.left) := by
      have hap : ∀ z, W.ι (toSchemeHom ii z) = toSchemeHom l₀ (toSchemeHom u z) := fun z =>
        congrArg (fun f => (toSchemeHom f) z) hsq
      ext w
      constructor
      · rintro ⟨z, rfl⟩
        show W.ι (toSchemeHom ii z) ∈ (Z : Set X.obj.left)
        exact hap z ▸ (hrange.le ⟨_, rfl⟩).1
      · intro hw
        obtain ⟨z, hz⟩ := hrange.ge ⟨hw, (hWV w.2).2⟩
        refine ⟨⟨z, show toSchemeHom l₀ z ∈ W from hz ▸ w.2⟩, W.ι.isEmbedding.injective ?_⟩
        exact (hap _).trans hz
    have : IsImmersion (toSchemeHom ii) := by
      have : IsImmersion (toSchemeHom ii ≫ W.ι) := by
        rw [show toSchemeHom ii ≫ W.ι = toSchemeHom u ≫ toSchemeHom l₀ from
          congrArg toSchemeHom hsq]
        infer_instance
      exact IsImmersion.of_comp _ W.ι
    have : IsClosedImmersion (toSchemeHom ii) := IsClosedImmersion.of_isPreimmersion _
      (hrangeii ▸ Z.isClosed.preimage W.ι.continuous)
    have : IsAffine W.toScheme := hW
    have : IsAffineHom (toSchemeHom (openInclusion X W)) := by
      have : IsAffineHom (W.ι ≫ X.obj.hom) := isAffineHom_of_isAffine _
      exact IsAffineHom.of_comp W.ι X.obj.hom
    have : IsImmersion (toSchemeHom (openInclusion X W)) := inferInstanceAs (IsImmersion W.ι)
    let A := (P.holPull (openInclusion X W)).obj K
    let N := (P.holPull ii).obj A
    obtain ⟨eA⟩ := nonempty_push_pull_iso_of_support P I ii A fun x hx => by
      obtain ⟨e⟩ := P.nonempty_holPullComp x (openInclusion X W)
      rcases hK (x ≫ openInclusion X W) with h | ⟨_, hxZ, -, -⟩
      · exact h.of_iso (e.app K)
      · exact absurd (hrangeii ▸ hxZ) hx
    have hN : N.obj.IsGE (c i - n) := by
      obtain ⟨e₁⟩ := I.operations.nonempty_pullComp_eq ii (openInclusion X W) hsq
      obtain ⟨e₂⟩ := P.nonempty_holPullComp u l₀
      refine isGE_obj_of_iso ((e₂.app K) ≪≫ (e₁.app K).symm)
        (isGE_pull_of_subsingleton_stalk P u N₀ fun q hq z => hV q hq _ ?_)
      exact hVV'.le (hWV z.2).1
    let η := (P.holOpenAdjunction (openInclusion X W)).unit.app K
    let L := (P.holPush (openInclusion X W)).obj A
    have hL : L.obj.IsGE (c i - n) :=
      isGE_directImage_of_isImmersion (openInclusion X W).hom A.property
        (isGE_obj_of_iso eA (isGE_directImage_of_isImmersion ii.hom N.property hN))
    have hLpush : ((P.holPush (toPoint X)).obj L).obj.IsGE (c i - n - n) := by
      refine isGE_push_toPoint_of_iso P I ii (openInclusion X W) eA ?_ hN
      have := smoothOfRelativeDimension_dimensionLocus S₀.obj n
      have : IsIso (dimensionLocus S₀.obj n).ι := by
        rw [top_le_iff.1 hn]
        exact (Scheme.topIso _).isIso_hom
      have hS₀ : SmoothOfRelativeDimension n S₀.obj.hom := by
        have h := smoothOfRelativeDimension_comp 0 n (inv (dimensionLocus S₀.obj n).ι)
          ((dimensionLocus S₀.obj n).ι ≫ S₀.obj.hom)
        rwa [Nat.zero_add, IsIso.inv_hom_id_assoc] at h
      have h := smoothOfRelativeDimension_comp 0 n (toSchemeHom l₀ ⁻¹ᵁ W).ι S₀.obj.hom
      rwa [Nat.zero_add] at h
    obtain ⟨C, g, h, hTr⟩ := distinguished_cocone_triangle η
    -- the difference lives on a smaller closed set
    let Z' : Closeds X.obj.left := ⟨(Z : Set X.obj.left) ∩ (W : Set X.obj.left)ᶜ,
      Z.isClosed.inter W.isOpen.isClosed_compl⟩
    have hC : CostalkBoundedOn P T Z' C (fun i => c i - 1) := fun x => by
      by_cases hxW : pointImage x ∈ W
      · exact Or.inl (Triangle.isZero₃_of_isIso₁ _ ((P.holPull x).map_distinguished _ hTr)
          (isIso_pull_map_unit P W K x hxW))
      have : IsIso (((P.holPull x).mapTriangle.obj (Triangle.mk η g h)).mor₃) :=
        (Triangle.isZero₁_iff_isIso₂ _
          (rot_of_distTriang _ ((P.holPull x).map_distinguished _ hTr))).1
            (isZero_pull_push_openInclusion P I W A x hxW)
      let e : (P.holPull x).obj C ≅ ((P.holPull x).obj K)⟦(1 : ℤ)⟧ :=
        @asIso _ _ _ _ ((P.holPull x).mapTriangle.obj (Triangle.mk η g h)).mor₃ this
      rcases hK x with h0 | ⟨i', hxZ, hxT, hx⟩
      · exact Or.inl (((shiftFunctor _ (1 : ℤ)).map_isZero h0).of_iso e)
      exact Or.inr ⟨i', ⟨hxZ, hxW⟩, hxT, isGE_obj_of_iso e.symm (isGE_obj_shift hx)⟩
    have hlt : Z' < Z := by
      refine lt_of_le_of_ne Set.inter_subset_left fun he => ?_
      have h1 : toSchemeHom l₀ s ∈ Z' := he.symm ▸ (hrange.le ⟨s, rfl⟩).1
      exact h1.2 hsW
    obtain ⟨ih₁, ih₂⟩ := ih Z' hlt C _ hC
    refine ⟨fun m hm => ?_, fun m hm => ?_⟩
    · exact isGE_obj₁_of_triangle hTr (isGE_obj_of_le hL (by have := hm i; omega))
        (ih₁ (m - 1) fun i' => by have := hm i'; omega)
    · exact isGE_obj₁_of_triangle_map (P.holPush (toPoint X)) hTr
        (isGE_obj_of_le hLpush (by have := hm i; omega))
        (ih₂ (m - 1) fun i' => by have := hm i'; omega)

end

variable (K : Hol.{w} X) (T : ι → Set X.obj.left) (d : ι → ℕ) (c : ι → ℤ)
  (hT : ∀ i, topologicalKrullDim (closure (T i)) ≤ d i)
  (hK : ∀ x : point ⟶ X, IsZero ((shriekPullback x.hom).obj K.obj) ∨
    ∃ i, pointImage x ∈ T i ∧ ((shriekPullback x.hom).obj K.obj).IsGE (c i)) (m : ℤ)

include I hT hK in
/-- **Lower bound from costalks.** With costalks in degrees at least `c i` on sets with closures of
dimension at most `d i`, and none elsewhere, a holonomic complex is in degrees at least any
`m ≤ c i - d i`. -/
theorem isGE_of_costalk (hm : ∀ i, m ≤ c i - d i) : K.obj.IsGE m :=
  (isGE_and_isGE_push_of_costalkBoundedOn P I T d hT ⊤ K c fun x =>
    (hK x).imp isZero_hol_of_isZero_obj fun ⟨i, h⟩ => ⟨i, trivial, h⟩).1 m hm

include I hT hK in
/-- **Lower bound on de Rham cohomology from costalks.** With costalks in degrees at least `c i`
on sets with closures of dimension at most `d i`, and none elsewhere, the de Rham cohomology of a
holonomic complex is in degrees at least any `m ≤ c i - 2 * d i`. -/
theorem isGE_push_point_of_costalk (hm : ∀ i, m ≤ c i - 2 * d i) :
    ((P.holPush (toPoint X)).obj K).obj.IsGE m :=
  (isGE_and_isGE_push_of_costalkBoundedOn P I T d hT ⊤ K c fun x =>
    (hK x).imp isZero_hol_of_isZero_obj fun ⟨i, h⟩ => ⟨i, trivial, h⟩).2 m hm

end SatakePackage.LanglandsSatake

end
