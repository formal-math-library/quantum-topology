import Canon.Other.Proofs.Lemmas.LinkHomology.Rouquier.Sequence

/-!
# Two cubes of complexes with the same corners

The abstract form of the braid relation: two cubes `A → V ⊕ M ⊕ U → S ⊕ T ⊕ S → E` and
`A' → U ⊕ M' ⊕ V → T ⊕ S ⊕ T → E` that share their lower corners have homotopy equivalent totals
if in each a copy of `S` (respectively `T`) splits off `M`, the complement of what it cancels in
`A` is carried to that in `A'`, compatibly with the edges to `U` and `V`.
-/

universe u

open CategoryTheory

noncomputable section

namespace Canon.Lemmas.LinkHomology

open Canon.LinkHomology Canon.LinkHomology.GradedBimodule

variable {k : Type u} [CommRing k] {n : ℕ}

variable (k n) in
/-- The corners that the two cubes share. -/
structure Corners where
  /-- The corner that is last in the first cube. -/
  U : CochainComplex (GradedBimodule k n) ℤ
  /-- The corner that is first in the first cube. -/
  V : CochainComplex (GradedBimodule k n) ℤ
  /-- The corner that occurs twice in the first cube. -/
  S : CochainComplex (GradedBimodule k n) ℤ
  /-- The corner that occurs once in the first cube. -/
  T : CochainComplex (GradedBimodule k n) ℤ
  /-- The final corner. -/
  E : CochainComplex (GradedBimodule k n) ℤ
  /-- The edge `U → S`. -/
  us : U ⟶ S
  /-- The edge `U → T`. -/
  ut : U ⟶ T
  /-- The edge `V → S`. -/
  vs : V ⟶ S
  /-- The edge `V → T`. -/
  vt : V ⟶ T
  /-- The edge `S → E`. -/
  es : S ⟶ E
  /-- The edge `T → E`. -/
  et : T ⟶ E
  hu : us ≫ es = ut ≫ et
  hv : vs ≫ es = vt ≫ et

/-- The corners, as seen from the second cube. -/
abbrev Corners.swap (c : Corners k n) : Corners k n :=
  ⟨c.V, c.U, c.T, c.S, c.E, c.vt, c.vs, c.ut, c.us, c.et, c.es, c.hv.symm, c.hu.symm⟩

/-- A cube on given corners. -/
structure Side (c : Corners k n) where
  /-- The initial corner. -/
  A : CochainComplex (GradedBimodule k n) ℤ
  /-- The middle corner. -/
  M : CochainComplex (GradedBimodule k n) ℤ
  /-- The edge `A → U`. -/
  aU : A ⟶ c.U
  /-- The edge `A → M`. -/
  aM : A ⟶ M
  /-- The edge `A → V`. -/
  aV : A ⟶ c.V
  /-- The edge from `M` to the first copy of `S`. -/
  m₁ : M ⟶ c.S
  /-- The edge from `M` to the second copy of `S`. -/
  m₃ : M ⟶ c.S
  aM_m₁ : aM ≫ m₁ = aU ≫ c.us
  aV_vt : aV ≫ c.vt = aU ≫ c.ut
  aM_m₃ : aM ≫ m₃ = aV ≫ c.vs
  m_es : m₁ ≫ c.es = m₃ ≫ c.es

variable {c : Corners k n}

namespace Side

variable (D : Side c)

/-- The second layer `V ⊕ M ⊕ U`. -/
abbrev layer₁ : CochainComplex (GradedBimodule k n) ℤ := prodComplex c.V (prodComplex D.M c.U)

/-- The third layer `S ⊕ T ⊕ S`. -/
abbrev layer₂ (c : Corners k n) : CochainComplex (GradedBimodule k n) ℤ :=
  prodComplex c.S (prodComplex c.T c.S)

/-- The map from `A` to the second layer. -/
def d₀ : D.A ⟶ D.layer₁ := prodComplexLift D.aV (prodComplexLift D.aM D.aU)

/-- The map from the second layer to the third. -/
def d₁ : D.layer₁ ⟶ layer₂ c :=
  prodComplexLift (prodSnd _ _ ≫ prodFst _ _ ≫ D.m₁ - prodSnd _ _ ≫ prodSnd _ _ ≫ c.us)
    (prodComplexLift (prodFst _ _ ≫ c.vt - prodSnd _ _ ≫ prodSnd _ _ ≫ c.ut)
      (prodFst _ _ ≫ c.vs - prodSnd _ _ ≫ prodFst _ _ ≫ D.m₃))

/-- The map from the third layer to the final corner. -/
def d₂ (c : Corners k n) : layer₂ c ⟶ c.E :=
  prodFst _ _ ≫ c.es - prodSnd _ _ ≫ prodFst _ _ ≫ c.et + prodSnd _ _ ≫ prodSnd _ _ ≫ c.es

theorem d₀_d₁ : D.d₀ ≫ D.d₁ = 0 := by
  refine prodComplex_hom_ext ?_ (prodComplex_hom_ext ?_ ?_) <;>
    simp [d₀, d₁, Preadditive.comp_sub, D.aM_m₁, D.aV_vt, D.aM_m₃]

theorem d₁_d₂ : D.d₁ ≫ d₂ c = 0 := by
  simp [d₁, d₂, Preadditive.comp_sub, Preadditive.comp_add, Preadditive.sub_comp, c.hu, c.hv,
    D.m_es]

/-- The last two layers. -/
abbrev tail : D.layer₁ ⟶ fiber (d₂ c) := fiberLift D.d₁ D.d₁_d₂

theorem d₀_tail : D.d₀ ≫ D.tail = 0 := by
  ext l : 1
  refine prod_hom_ext ?_ ?_
  · simpa [tail, fiberLift] using congrArg (fun φ ↦ φ.f l) D.d₀_d₁
  · simp [tail, fiberLift]

/-- The total complex of a cube. -/
def total : CochainComplex (GradedBimodule k n) ℤ := fiber (fiberLift D.d₀ D.d₀_tail)

/-- Data splitting a copy of `S` off `M` and cancelling its complement against `A`. -/
structure Splitting where
  /-- The map back from `M` to `A`. -/
  back : D.M ⟶ D.A
  /-- The inclusion of `S` in `M`. -/
  sec : c.S ⟶ D.M
  sec_m₁ : sec ≫ D.m₁ = 𝟙 c.S
  sec_m₃ : sec ≫ D.m₃ = 𝟙 c.S
  sec_back : sec ≫ back = 0
  split : back ≫ D.aM + D.m₁ ≫ sec - back ≫ D.aM ≫ D.m₁ ≫ sec = 𝟙 D.M

end Side

/-- Compatibility of a map between the initial corners with the edges. -/
structure Transfer {D : Side c} {D' : Side c.swap} (P : D.Splitting) (P' : D'.Splitting) where
  /-- The map of initial corners. -/
  map : D.A ⟶ D'.A
  map_aV : map ≫ D'.aV = D.aU - D.aM ≫ P.back ≫ D.aU
  map_aU : map ≫ D'.aU = D.aV - D.aM ≫ P.back ≫ D.aV
  map_aM_back : map ≫ D'.aM ≫ P'.back = 0

namespace Transfer

variable {D : Side c} {D' : Side c.swap} {P : D.Splitting} {P' : D'.Splitting}
  (Φ : Transfer P P')

theorem map_aM : Φ.map ≫ D'.aM = (D.aV - D.aM ≫ P.back ≫ D.aV) ≫ c.vt ≫ P'.sec := by
  have h := congrArg (fun φ ↦ Φ.map ≫ D'.aM ≫ φ) P'.split
  simp only [Preadditive.comp_add, Preadditive.comp_sub, reassoc_of% Φ.map_aM_back,
    Limits.zero_comp, Category.comp_id, zero_add, sub_zero] at h
  rw [← h, reassoc_of% D'.aM_m₁, reassoc_of% Φ.map_aU]

/-- The map of second layers. -/
def map₁ (P : D.Splitting) (P' : D'.Splitting) : D.layer₁ ⟶ D'.layer₁ :=
  prodComplexLift (prodSnd _ _ ≫ prodSnd _ _ - prodSnd _ _ ≫ prodFst _ _ ≫ P.back ≫ D.aU)
    (prodComplexLift
      ((prodFst _ _ - prodSnd _ _ ≫ prodFst _ _ ≫ P.back ≫ D.aV) ≫ c.vt ≫ P'.sec)
      (prodFst _ _ - prodSnd _ _ ≫ prodFst _ _ ≫ P.back ≫ D.aV))

/-- The map of third layers. -/
def map₂ (c : Corners k n) : Side.layer₂ c ⟶ Side.layer₂ c.swap :=
  prodComplexLift 0
    (prodComplexLift (-(prodFst _ _ + prodSnd _ _ ≫ prodSnd _ _))
      (-(prodSnd _ _ ≫ prodFst _ _)))

theorem d₀_map₁ : D.d₀ ≫ map₁ P P' = Φ.map ≫ D'.d₀ := by
  refine prodComplex_hom_ext ?_ (prodComplex_hom_ext ?_ ?_) <;>
    simp [Side.d₀, map₁, Preadditive.comp_sub, Preadditive.sub_comp, Φ.map_aV, Φ.map_aU,
      Φ.map_aM]

theorem back_aM_sub (P : D.Splitting) :
    P.back ≫ D.aM ≫ D.m₁ - P.back ≫ D.aM ≫ D.m₃ = D.m₁ - D.m₃ := by
  have h₁ := congrArg (· ≫ D.m₁) P.split
  have h₃ := congrArg (· ≫ D.m₃) P.split
  simp only [Preadditive.add_comp, Preadditive.sub_comp, Category.assoc, P.sec_m₁, P.sec_m₃,
    Category.comp_id, Category.id_comp] at h₁ h₃
  rw [← sub_eq_zero, ← neg_eq_zero, ← sub_eq_zero.2 h₃]
  abel

theorem d₁_map₂ (P : D.Splitting) (P' : D'.Splitting) : D.d₁ ≫ map₂ c = map₁ P P' ≫ D'.d₁ := by
  refine prodComplex_hom_ext ?_ (prodComplex_hom_ext ?_ ?_)
  · simp [Side.d₁, map₂, map₁, Preadditive.comp_sub, Preadditive.sub_comp, P'.sec_m₁]
  · have h := congrArg (fun φ ↦ prodSnd c.V (prodComplex D.M c.U) ≫ prodFst D.M c.U ≫ φ)
      (back_aM_sub P)
    simp only [Preadditive.comp_sub, D.aM_m₁, D.aM_m₃] at h
    simp [Side.d₁, map₂, map₁, Preadditive.comp_sub, Preadditive.sub_comp, Preadditive.comp_neg,
      Preadditive.comp_add]
    rw [← sub_eq_zero] at h ⊢
    rw [← h]
    abel
  · simp [Side.d₁, map₂, map₁, Preadditive.comp_sub, Preadditive.sub_comp, P'.sec_m₃,
      D.aV_vt]

theorem map₂_d₂ (c : Corners k n) : map₂ c ≫ Side.d₂ c.swap = Side.d₂ c := by
  simp [Side.d₂, map₂, Preadditive.comp_add, Preadditive.add_comp, Preadditive.comp_sub]
  abel

/-- The map of the last two layers. -/
def tailMap : fiber (Side.d₂ c) ⟶ fiber (Side.d₂ c.swap) :=
  fiberMap (map₂ c) (𝟙 c.E) (by rw [map₂_d₂, Category.comp_id])

theorem tail_tailMap (P : D.Splitting) (P' : D'.Splitting) :
    D.tail ≫ tailMap = map₁ P P' ≫ D'.tail := by
  rw [Side.tail, tailMap, fiberLift_fiberMap, Side.tail, comp_fiberLift]
  simp only [d₁_map₂ P P']

/-- The map of totals. -/
def hom : D.total ⟶ D'.total :=
  fiberMap Φ.map (fiberMap (map₁ P P') tailMap (tail_tailMap P P'))
    (by
      refine (fiberLift_fiberMap _ _ _ _ _).trans (Eq.trans ?_ (comp_fiberLift _ _ _).symm)
      simp only [d₀_map₁ Φ])

variable (Ψ : Transfer P' (P : (D : Side c.swap.swap).Splitting))

/-- The map back from the third layer to the second. -/
def back₂ (P : D.Splitting) : Side.layer₂ c ⟶ D.layer₁ :=
  prodComplexLift 0 (prodComplexLift (prodFst _ _ ≫ P.sec) 0)

/-- The map back from the second layer to `A`. -/
def back₁ (P : D.Splitting) : D.layer₁ ⟶ D.A := prodSnd _ _ ≫ prodFst _ _ ≫ P.back

theorem id_eq₂ : 𝟙 (Side.layer₂ c) = back₂ P ≫ D.d₁ + map₂ c ≫ map₂ c.swap := by
  refine prodComplex_hom_ext ?_ (prodComplex_hom_ext ?_ ?_) <;>
    simp [back₂, Side.d₁, map₂, Preadditive.comp_sub, Preadditive.comp_add, Preadditive.add_comp,
      P.sec_m₁, P.sec_m₃]

theorem id_eq₁ (P : D.Splitting) (P' : D'.Splitting) :
    𝟙 D.layer₁ = D.d₁ ≫ back₂ P + (back₁ P ≫ D.d₀ + map₁ P P' ≫ map₁ P' P) := by
  refine prodComplex_hom_ext ?_ (prodComplex_hom_ext ?_ ?_)
  · simp [back₂, back₁, Side.d₁, Side.d₀, map₁, Preadditive.comp_sub,
      Preadditive.add_comp, Preadditive.sub_comp, reassoc_of% P'.sec_back]
  · have h := congrArg (fun φ ↦ prodSnd c.V (prodComplex D.M c.U) ≫ prodFst D.M c.U ≫ φ) P.split
    simp only [Preadditive.comp_sub, Preadditive.comp_add, Category.comp_id,
      reassoc_of% D.aM_m₁] at h
    simp [back₂, back₁, Side.d₁, Side.d₀, map₁, Preadditive.comp_sub,
      Preadditive.add_comp, Preadditive.sub_comp, reassoc_of% P'.sec_back]
    rw [← sub_eq_zero] at h ⊢
    rw [← neg_eq_zero, ← h]
    abel
  · simp [back₂, back₁, Side.d₁, Side.d₀, map₁, Preadditive.comp_sub,
      Preadditive.add_comp, Preadditive.sub_comp, reassoc_of% P'.sec_back]

theorem tailMap_comp :
    tailMap (c := c) ≫ tailMap (c := c.swap) = fiberMap (map₂ c ≫ map₂ c.swap) (𝟙 c.E)
      (by rw [Category.assoc, map₂_d₂, map₂_d₂, Category.comp_id]) := by
  rw [tailMap, tailMap, fiberMap_comp]
  simp only [Category.comp_id]

/-- The homotopy on the last three layers. -/
def tailHomotopy (P : D.Splitting) (P' : D'.Splitting) :
    Homotopy (𝟙 (fiber D.tail)) ((fiberFst _ ≫ back₁ P) ≫ fiberLift D.d₀ D.d₀_tail +
      fiberMap (map₁ P P') tailMap (tail_tailMap P P') ≫
        fiberMap (map₁ P' P) tailMap (tail_tailMap P' P)) := by
  refine ((Homotopy.ofEq (fiberMap_id D.tail).symm).trans
    (fiberBackHomotopy (α' := back₁ P ≫ D.d₀ + map₁ P P' ≫ map₁ P' P)
      (β' := tailMap ≫ tailMap) (by simp) ?_ (fiberFst _ ≫ back₂ P) ?_ (Homotopy.ofEq ?_)
      (fun _ _ ↦ Limits.comp_zero))).trans (Homotopy.ofEq ?_)
  · rw [Preadditive.add_comp, Category.assoc, Category.assoc, D.d₀_tail, Limits.comp_zero,
      zero_add, reassoc_of% (tail_tailMap P P'), (tail_tailMap P' P)]
  · rw [fiberLift_fst_assoc, id_eq₁ P P']
  · rw [tailMap_comp]
    ext l : 1
    have h := congrArg (fun φ ↦ fst ((Side.layer₂ c).X l) (c.E.X (l - 1)) ≫ φ.f l)
      (id_eq₂ (P := P))
    simp only [HomologicalComplex.id_f, HomologicalComplex.add_f_apply, HomologicalComplex.comp_f,
      Category.comp_id, Preadditive.comp_add] at h
    change 𝟙 (((Side.layer₂ c).X l).prod (c.E.X (l - 1))) = _
    refine prod_hom_ext ?_ ?_
    · simpa [fiberFst, Side.tail, fiberLift, Preadditive.add_comp] using h
    · simp [fiberFst, Side.tail, fiberLift, Preadditive.add_comp]
  · rw [fiberMap_comp]
    ext l : 1
    refine prod_hom_ext ?_ ?_ <;> simp [fiberFst, fiberLift, Preadditive.add_comp]

theorem fiberLift_tailHomotopy (P : D.Splitting) (P' : D'.Splitting) (i j : ℤ) :
    (fiberLift D.d₀ D.d₀_tail).f i ≫ (tailHomotopy P P').hom i j = 0 := by
  simp [tailHomotopy]
  exact lift_fiberBackHomotopy _ _ _ _ _ _ _ _ _ _

/-- One composite of the two maps of totals is homotopic to the identity. -/
def homotopy (h : 𝟙 D.A = D.aM ≫ P.back + Φ.map ≫ Ψ.map) :
    Homotopy (𝟙 D.total) (Φ.hom ≫ Ψ.hom) := by
  refine ((Homotopy.ofEq (fiberMap_id _).symm).trans
    (fiberBackHomotopy (α' := Φ.map ≫ Ψ.map)
      (β' := fiberMap (map₁ P P') tailMap (tail_tailMap P P') ≫
        fiberMap (map₁ P' P) tailMap (tail_tailMap P' P))
      (by simp) ?_ (fiberFst _ ≫ back₁ P) ?_ (tailHomotopy P P')
      (fiberLift_tailHomotopy P P'))).trans (Homotopy.ofEq (fiberMap_comp _ _ _ _ _ _).symm)
  · rw [fiberMap_comp]
    refine (fiberLift_fiberMap _ _ _ _ _).trans (Eq.trans ?_ (comp_fiberLift _ _ _).symm)
    simp only [Category.assoc, ← d₀_map₁ Ψ, reassoc_of% d₀_map₁ Φ]
  · rw [fiberLift_fst_assoc, h]
    simp [Side.d₀, back₁]

/-- The two totals are homotopy equivalent. -/
def equiv (h : 𝟙 D.A = D.aM ≫ P.back + Φ.map ≫ Ψ.map)
    (h' : 𝟙 D'.A = D'.aM ≫ P'.back + Ψ.map ≫ Φ.map) : HomotopyEquiv D.total D'.total where
  hom := Φ.hom
  inv := Ψ.hom
  homotopyHomInvId := (homotopy Φ Ψ h).symm
  homotopyInvHomId := (homotopy (c := c.swap) (D := D') (D' := D) (P := P') (P' := P) Ψ Φ h').symm

end Transfer

end Canon.Lemmas.LinkHomology
