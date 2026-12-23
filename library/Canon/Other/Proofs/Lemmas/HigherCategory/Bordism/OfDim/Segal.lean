import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.EssentiallyConstant
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GammaSegal
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OfDim.Kan
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OfDim.Looping
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.SegalSquare
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.InnerRetract

/-!
# Bordisms with fewer directions of composition than dimensions form Segal spaces

Putting families into the gaps of the first `d` directions and taking loopings are maps between
the bordisms of dimension `d + r` in `r` directions and the inner parts of all bordisms at the
indices `1` in the first `d` directions, natural in the remaining indices and commuting with the
projections of labels. They compose to the squashing of coordinates, which is homotopic to the
identity. So the Segal conditions pass from all bordisms to those in fewer directions.

## Main definitions

* `Canon.Bordism.gapTransformation`, `Canon.Bordism.intoGapMap`, `Canon.Bordism.loopingMap`

## Main results

* `Canon.isSymmetricMonoidalNFoldSegalSpace_pBordOfDim`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace Canon.Bordism

variable {d r m m' : ℕ} {a b : SimplexCategory}

/-- The multi-simplex with indices `1` in the first `d` directions. -/
abbrev gapIndex (d : ℕ) (k : MultiSimplex r) : MultiSimplex (d + r) :=
  (MultiSimplex.innerIncl fun _ : Fin d ↦ (⦋1⦌ : SimplexCategory)).obj k

/-- The lengths of the multi-simplex with indices `1` in the first `d` directions. -/
abbrev gapLen (d : ℕ) (k : MultiSimplex r) (j : Fin (d + r)) : ℕ := (gapIndex d k j).len

/-- In the remaining directions the lengths are the given ones. -/
theorem gapLen_natAdd (k : MultiSimplex r) (i : Fin r) :
    gapLen d k (Fin.natAdd d i) = (k i).len := by simp [gapLen, gapIndex]

/-- The first directions have gaps. -/
theorem gapLen_castAdd_ne_zero (k : MultiSimplex r) (i : Fin d) :
    gapLen d k (Fin.castAdd r i) ≠ 0 := by simp [gapLen, gapIndex]

/-- Reading an index of a remaining direction among all directions. -/
def gapCast (k : MultiSimplex r) (i : Fin r) :
    Fin (gapLen d k (Fin.natAdd d i) + 1) →o Fin ((k i).len + 1) :=
  ⟨Fin.cast (congrArg (· + 1) (gapLen_natAdd k i)), fun _ _ h ↦ h⟩

/-- Reading an index among all directions in its remaining direction. -/
def gapCastInv (k : MultiSimplex r) (i : Fin r) :
    Fin ((k i).len + 1) →o Fin (gapLen d k (Fin.natAdd d i) + 1) :=
  ⟨Fin.cast (congrArg (· + 1) (gapLen_natAdd k i).symm), fun _ _ h ↦ h⟩

/-- The map of an equality of indices casts them. -/
theorem eqToHom_toOrderHom_apply {x y : SimplexCategory} (h : x = y) (j : Fin (x.len + 1)) :
    (eqToHom h).toOrderHom j = Fin.cast (by rw [h]) j := by
  subst h
  rfl

/-- A map of the remaining indices, among all directions. -/
def gapHom {k k' : MultiSimplex r} (u : k' ⟶ k) (j : Fin (d + r)) :
    Fin (gapLen d k' j + 1) →o Fin (gapLen d k j + 1) :=
  ((MultiSimplex.innerIncl fun _ : Fin d ↦ (⦋1⦌ : SimplexCategory)).map u j).toOrderHom

/-- In the first directions a map of indices is bijective. -/
theorem bijective_gapHom {k k' : MultiSimplex r} (u : k' ⟶ k) (i : Fin d) :
    Function.Bijective (gapHom (d := d) u (Fin.castAdd r i)) := by
  unfold gapHom
  rw [MultiSimplex.innerIncl_map_castAdd]
  exact ⟨fun x y h ↦ by simpa [eqToHom_toOrderHom_apply, Fin.ext_iff] using h,
    fun y ↦ ⟨Fin.cast (by simp [gapLen, gapIndex]) y, by simp⟩⟩

/-- In the remaining directions a map of indices is the given one, read forwards. -/
theorem gapHom_natAdd {k k' : MultiSimplex r} (u : k' ⟶ k) (i : Fin r) :
    (gapCast (d := d) k i).comp (gapHom u (Fin.natAdd d i)) =
      ((u i).toOrderHom).comp (gapCast k' i) := by
  refine OrderHom.ext _ _ (funext fun x ↦ ?_)
  unfold gapHom
  rw [MultiSimplex.innerIncl_map_natAdd]
  simp
  rfl

/-- In the remaining directions a map of indices is the given one, read backwards. -/
theorem gapHom_natAdd_inv {k k' : MultiSimplex r} (u : k' ⟶ k) (i : Fin r) :
    (gapHom (d := d) u (Fin.natAdd d i)).comp (gapCastInv k' i) =
      (gapCastInv k i).comp (u i).toOrderHom := by
  refine OrderHom.ext _ _ (funext fun x ↦ ?_)
  unfold gapHom
  rw [MultiSimplex.innerIncl_map_natAdd]
  simp
  rfl

/-- The identity of the remaining indices gives the identity of all indices. -/
theorem gapHom_id (k : MultiSimplex r) : gapHom (d := d) (𝟙 k) = fun _ ↦ OrderHom.id := by
  funext j
  simp [gapHom]

/-- A family in the remaining directions put into the gaps of all directions. -/
noncomputable def toGap {k : MultiSimplex r}
    (v : BordismFamilyOfDim (d + r) r m (fun i ↦ (k i).len) a.len) :
    BordismFamily (d + r) m (gapLen d k) a.len :=
  (v.reindex some (gapCast k) (𝟙 a)).intoGap

/-- The looping of a family in all directions, in the remaining directions. -/
noncomputable def ofGap {k : MultiSimplex r} (w : BordismFamily (d + r) m (gapLen d k) a.len) :
    BordismFamilyOfDim (d + r) r m (fun i ↦ (k i).len) a.len :=
  w.looping.reindex some (gapCastInv k) (𝟙 a)

/-- Putting into the gaps commutes with reindexing. -/
theorem toGap_reindex {k k' : MultiSimplex r}
    (v : BordismFamilyOfDim (d + r) r m (fun i ↦ (k i).len) b.len)
    (φ : Fin m → Option (Fin m')) (u : k' ⟶ k) (f : a ⟶ b) :
    toGap (v.reindex φ (fun i ↦ (u i).toOrderHom) f) =
      (toGap v).reindex φ (gapHom u) f := by
  rw [toGap, toGap, ← BordismFamilyOfDim.intoGap_reindex (hg := bijective_gapHom u),
    BordismFamilyOfDim.reindex_reindex, BordismFamilyOfDim.reindex_reindex]
  congr 2
  · funext β
    simp
  · exact funext fun i ↦ (gapHom_natAdd u i).symm

/-- Looping back from the gaps commutes with reindexing along injective maps of labels. -/
theorem ofGap_reindex {k k' : MultiSimplex r} (w : BordismFamily (d + r) m (gapLen d k) b.len)
    (φ : Fin m → Option (Fin m'))
    (hφ : ∀ β γ β', φ β = some β' → φ γ = some β' → β = γ)
    (u : k' ⟶ k) (f : a ⟶ b) :
    ofGap (w.reindex φ (gapHom u) f) = (ofGap w).reindex φ (fun i ↦ (u i).toOrderHom) f := by
  rw [ofGap, ofGap, w.looping_reindex φ hφ _ (bijective_gapHom u),
    BordismFamilyOfDim.reindex_reindex, BordismFamilyOfDim.reindex_reindex]
  congr 1
  · funext β
    simp
  · exact funext fun i ↦ gapHom_natAdd_inv u i

/-- Putting into the gaps and taking the looping squashes the first coordinates. -/
theorem ofGap_toGap {k : MultiSimplex r}
    (v : BordismFamilyOfDim (d + r) r m (fun i ↦ (k i).len) a.len) :
    ofGap (toGap v) = v.squash d (ContinuousMap.const _ 1) := by
  rw [ofGap, toGap, BordismFamilyOfDim.looping_intoGap _ (gapLen_castAdd_ne_zero k),
    BordismFamilyOfDim.squash_reindex, BordismFamilyOfDim.reindex_reindex]
  refine congrArg (BordismFamilyOfDim.squash · d _) ?_
  refine Eq.trans ?_ v.reindex_id
  congr 1

/-- Putting into the gaps commutes with maps of labels. -/
theorem toGap_reindex_labels {k : MultiSimplex r}
    (v : BordismFamilyOfDim (d + r) r m (fun i ↦ (k i).len) a.len)
    (φ : Fin m → Option (Fin m')) :
    toGap (v.reindex φ (fun _ ↦ OrderHom.id) (𝟙 a)) =
      (toGap v).reindex φ (fun _ ↦ OrderHom.id) (𝟙 a) := by
  rw [← gapHom_id k]
  exact toGap_reindex v φ (𝟙 k) (𝟙 a)

/-- Putting into the gaps commutes with maps of simplices. -/
theorem toGap_map {k : MultiSimplex r}
    (v : BordismFamilyOfDim (d + r) r m (fun i ↦ (k i).len) b.len) (f : a ⟶ b) :
    toGap (v.reindex some (fun _ ↦ OrderHom.id) f) =
      (toGap v).reindex some (fun _ ↦ OrderHom.id) f := by
  rw [← gapHom_id k]
  exact toGap_reindex v some (𝟙 k) f

/-- Looping back from the gaps commutes with injective maps of labels. -/
theorem ofGap_reindex_labels {k : MultiSimplex r}
    (w : BordismFamily (d + r) m (gapLen d k) b.len) (φ : Fin m → Option (Fin m'))
    (hφ : ∀ β γ β', φ β = some β' → φ γ = some β' → β = γ) (f : a ⟶ b) :
    ofGap (w.reindex φ (fun _ ↦ OrderHom.id) f) =
      (ofGap w).reindex φ (fun _ ↦ OrderHom.id) f := by
  rw [← gapHom_id k]
  exact ofGap_reindex w φ hφ (𝟙 k) f

/-- A family put into the gaps avoids the intervals of the first `d` directions. -/
theorem avoidsFirst_toGap {k : MultiSimplex r}
    (v : BordismFamilyOfDim (d + r) r m (fun i ↦ (k i).len) a.len) (β : Fin m) :
    (toGap v).intervals.AvoidsFirst d ((toGap v).part β) :=
  BordismFamilyOfDim.avoidsFirst_intoGap _ β

/-- A family put into the gaps has as looping the squashed family. -/
theorem isLoopingOf_toGap {k : MultiSimplex r}
    (v : BordismFamilyOfDim (d + r) r m (fun i ↦ (k i).len) a.len) :
    IsLoopingOf (v.squash d (ContinuousMap.const _ 1)) (toGap v).toOfDim := by
  have hK : ∀ i : Fin d, gapLen d k (Fin.castAdd r i) = 1 := fun i ↦ by simp [gapLen, gapIndex]
  have h := BordismFamilyOfDim.isLoopingOf_intoGap (v.reindex some (gapCast k) (𝟙 a)) hK
  refine ⟨fun i ↦ ⟨(gapLen_natAdd k i).symm, fun j s ↦ ?_⟩, h.2.1, fun β ↦ ?_, hK⟩
  · obtain ⟨_, e⟩ := h.1 i
    have e' := e (gapCastInv k i j) s
    simp only [BordismFamilyOfDim.squash_intervals, BordismFamilyOfDim.reindex,
      IntervalGrid.reindex, IntervalFamily.reindex, Function.comp_apply,
      TopologicalSimplex.map_id] at e' ⊢
    exact e'
  · refine Eq.trans ?_ (h.2.2.1 β)
    refine congrArg (squashFirst d (ContinuousMap.const _ 1) '' ·)
      (Set.ext fun q ↦ ⟨fun hq ↦ ?_, ?_⟩)
    · refine ⟨fun i ↦ ?_, β, rfl, by simpa [TopologicalSimplex.map_id] using hq⟩
      have hl : gapCast (d := d) k i (Fin.last _) = Fin.last _ := Fin.ext (gapLen_natAdd k i)
      simpa [timeParam, IntervalGrid.reindex, IntervalFamily.reindex, TopologicalSimplex.map_id,
        hl, show gapCast (d := d) k i 0 = 0 from Fin.ext rfl] using
        (v.isBordismFamily β).mem_box q hq i
    · rintro ⟨-, γ, hγ, hq⟩
      cases Option.some_injective _ hγ
      simpa [TopologicalSimplex.map_id] using hq

variable (d r) in
/-- Bordisms in the remaining directions put into the gaps, naturally in labels and indices. -/
noncomputable def gapTransformation : PBordOfDim (d + r) r ⟶
    (𝟭 SegalGamma).prod (MultiSimplex.innerIncl fun _ : Fin d ↦
      (⦋1⦌ : SimplexCategory)).op ⋙ PBord (d + r) where
  app A :=
    { app := fun L ↦ ↾fun v ↦ toGap (a := L.unop) (k := A.2.unop) v
      naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun v ↦
        toGap_map (k := A.2.unop) v f.unop }
  naturality A _ u := NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun v ↦
    toGap_reindex (k := A.2.unop) (a := L.unop) (b := L.unop) v u.1.toFun u.2.unop (𝟙 _))

variable (d r) in
/-- Bordisms in the remaining directions put into the gaps, as a map of spaces. -/
noncomputable def intoGapMap (m : ℕ) :
    (PBordOfDim (d + r) r).level m ⟶
      ((PBord (d + r)).level m).innerPart fun _ : Fin d ↦ (⦋1⦌ : SimplexCategory) where
  app k := (gapTransformation d r).app (SegalGamma.mk m, k)
  naturality k _ u := NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun v ↦
    toGap_reindex (k := k.unop) (a := L.unop) (b := L.unop) v some u.unop (𝟙 _))

variable (d r) in
/-- Loopings, as a map of spaces. -/
noncomputable def loopingMap (m : ℕ) :
    ((PBord (d + r)).level m).innerPart (fun _ : Fin d ↦ (⦋1⦌ : SimplexCategory)) ⟶
      (PBordOfDim (d + r) r).level m where
  app k :=
    { app := fun L ↦ ↾fun w ↦ ofGap (a := L.unop) (k := k.unop) w
      naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun w ↦
        ofGap_reindex_labels (k := k.unop) w some
          (fun _ _ _ h h' ↦ Option.some_injective _ (h.trans h'.symm)) f.unop }
  naturality k _ u := NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun w ↦
    ofGap_reindex (k := k.unop) (a := L.unop) (b := L.unop) w some
      (fun _ _ _ h h' ↦ Option.some_injective _ (h.trans h'.symm)) u.unop (𝟙 _))

/-- The composite of the two maps is homotopic to the identity. -/
theorem isHomotopic_intoGapMap_loopingMap (m : ℕ) (k : (MultiSimplex r)ᵒᵖ) :
    IsHomotopic ((intoGapMap d r m ≫ loopingMap d r m).app k) (𝟙 _) := by
  let op' : ∀ L, (((PBordOfDim (d + r) r).level m).obj k).obj L →
      C(TopologicalSimplex L.unop.len, unitInterval) →
        (((PBordOfDim (d + r) r).level m).obj k).obj L :=
    fun L x u ↦ BordismFamilyOfDim.squash (x : BordismFamilyOfDim (d + r) r m
      (fun i ↦ (k.unop i).len) L.unop.len) d u
  have h : ∀ L L' (f : L ⟶ L') x u,
      op' L' ((((PBordOfDim (d + r) r).level m).obj k).map f x)
          (u.comp (TopologicalSimplex.map f.unop)) =
        (((PBordOfDim (d + r) r).level m).obj k).map f (op' L x u) := fun L L' f x u ↦
    (BordismFamilyOfDim.squash_reindex (a := L'.unop) (b := L.unop) x d u some
      (fun _ ↦ OrderHom.id) f.unop).symm
  refine (IsHomotopic.of_homotopy (homotopyOfParam op' h) (ι₀_homotopyOfParam _ fun L x u hu ↦
    BordismFamilyOfDim.squash_eq_self _ d hu) (ι₁_homotopyOfParam _ fun L x u hu ↦ ?_)).symm
  refine Eq.trans ?_ (ofGap_toGap (a := L.unop) (k := k.unop) x).symm
  exact congrArg _ (ContinuousMap.ext fun s ↦ Subtype.ext (hu s))

/-- The composite of the two maps is a levelwise weak equivalence. -/
theorem isLevelwiseWeakEquivalence_intoGapMap_loopingMap (m : ℕ) :
    IsLevelwiseWeakEquivalence (intoGapMap d r m ≫ loopingMap d r m) := fun k ↦
  IsWeakEquivalence.of_isHomotopic (g := 𝟙 _)
    (by rw [Category.comp_id]; exact isHomotopic_intoGapMap_loopingMap m k)
    (by rw [Category.id_comp]; exact isHomotopic_intoGapMap_loopingMap m k)

/-- A projection of labels has at most one source for each label. -/
theorem proj_injOn (m : ℕ) (β : Fin m) (γ γ' : Fin m) (β' : Fin 1)
    (h : (SegalGamma.proj m β).toFun γ = some β')
    (h' : (SegalGamma.proj m β).toFun γ' = some β') : γ = γ' := by
  simp only [SegalGamma.proj] at h h'
  split_ifs at h h'
  simp_all

end Canon.Bordism

namespace Canon

open Bordism

/-- Bordisms of dimension `d + r` in `r` directions of composition form a symmetric monoidal
`r`-fold Segal space under disjoint union. -/
theorem isSymmetricMonoidalNFoldSegalSpace_pBordOfDim (d r : ℕ) :
    (PBordOfDim (d + r) r).IsSymmetricMonoidalNFoldSegalSpace := by
  have hB : (PBord (d + r)).IsSymmetricMonoidalNFoldSegalSpace :=
    ⟨fun m ↦ ⟨⟨fun k ↦ kanComplex_pBord (SegalGamma.mk m, k),
        fun i k ↦ isSegalSpace_direction_pBord m i k⟩,
        fun i k hk ↦ isWeakEquivalence_toZeroAbove_pBord m i k hk⟩,
      isWeakEquivalence_segalMap_pBord⟩
  refine hB.of_weakRetract_innerPart _ (kanComplex_pBordOfDim (d + r)) (intoGapMap d r)
    (loopingMap d r) (fun m β k ↦ ?_) (fun m β k ↦ ?_)
    isLevelwiseWeakEquivalence_intoGapMap_loopingMap
  · exact NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun v ↦
      toGap_reindex_labels (k := k.unop) (a := L.unop) v (SegalGamma.proj m β).toFun)
  · exact NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun w ↦
      ofGap_reindex_labels (k := k.unop) (a := L.unop) w (SegalGamma.proj m β).toFun
        (proj_injOn m β) (𝟙 _))

end Canon
