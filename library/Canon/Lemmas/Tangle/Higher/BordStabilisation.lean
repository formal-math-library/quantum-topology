import Canon.Lemmas.HigherCat.UnderlyingEmInsert
import Canon.Tangle.Higher.Stabilisation
import Canon.Tangle.Higher.ToBord

/-!
# The map to framed bordisms commutes with stabilisation

A family of tangles and the same family with one more coordinate have the same framed pieces in
`ℝ^∞ × ℝ^k`: the new coordinate squashes to `0`, the transport commutes with the inclusion of the
hyperplane, and the cells do not see the new entry `⦋1⦌`.

## Main results

* `HigherTangle.Tang.stabilisation_comp_toBord`: the square commutes.
-/

open CategoryTheory Simplicial Opposite Bundle ContinuousLinearMap

namespace HigherTangle

open HigherBord HigherCat InfinityCat

variable {m k l : ℕ} {K : Fin (m + k) → SimplexCategory}
  (σ : TangSimplex 0 m k (fun i => (K i).len) l)

/-- Forgetting the new coordinate of the vector of a point. -/
theorem dropNewVec_euclid (u : (Fin 0 → ℝ) × (Fin (m + 1 + k) → ℝ)) :
    dropNewVec 0 m k (euclid 0 (m + 1 + k) u) =
      euclid 0 (m + k) (u.1, fun j => u.2 (skipNew m k j)) := by
  ext i
  rcases i with i | i
  · exact i.elim0
  · rfl

/-- The complements of the framing with one more coordinate are the images of the old ones. -/
theorem TangSimplex.complPath_insertCoord (x : σ.insertCoord.M) :
    σ.insertCoord.complPath x =
      fun t => ProjectionPath.conj (inclNew 0 m k) (σ.complPath ⟨dropNew x.1, x.2.1⟩ t) := by
  funext t
  have hP : ((σ.insertCoord.framing x.1.2.2).toFun ⟨_, euclid_mem_fibre x.2⟩ t).1 =
      StarProjection.mapAddLine (inclNew 0 m k) (newVec 0 m k)
        ((σ.framing (dropNew x.1).2.2).toFun ⟨_, euclid_mem_fibre x.2.1⟩ t).1 := by
    refine congrArg (StarProjection.mapAddLine (inclNew 0 m k) (newVec 0 m k))
      (congrArg Subtype.val (σ.framing_congr_point _ ?_ _ _ t))
    exact (adjoint_inclNew _).trans (dropNewVec_euclid (x.1.1, x.1.2.1))
  ext1 w
  simp only [TangSimplex.complPath, ProjectionPath.conj, hP, StarProjection.mapAddLine, sub_apply,
    one_apply_eq_self, ContinuousLinearMap.comp_apply, add_apply,
    LinearIsometry.coe_toContinuousLinearMap, map_sub]
  rw [Submodule.starProjection_unit_singleton ℝ norm_newVec, inner_newVec, adjoint_inclNew]
  nth_rewrite 1 [self_eq_inclNew_add w]
  abel

/-- The tangential framing with one more coordinate. -/
theorem TangSimplex.tangentFrame_insertCoord (x : σ.insertCoord.M)
    (u : (Fin 0 → ℝ) × (Fin (m + 1 + k) → ℝ)) :
    σ.insertCoord.tangentFrame x u =
      σ.tangentFrame ⟨dropNew x.1, x.2.1⟩ (u.1, fun j => u.2 (skipNew m k j)) := by
  ext j
  have h : ProjectionPath.transport (σ.insertCoord.complPath x) =
      ProjectionPath.conj (inclNew 0 m k)
        (ProjectionPath.transport (σ.complPath ⟨dropNew x.1, x.2.1⟩)) := by
    rw [σ.complPath_insertCoord x]
    exact ProjectionPath.transport_conj _ _
  simp [TangSimplex.tangentFrame, h, ProjectionPath.conj, adjoint_inclNew, dropNewVec_euclid]
  simp [inclNew, insertSlot]

/-- Squashing a point of the hyperplane of the old coordinates. -/
theorem toInf_squashTotal_of_newCoord {x : Total 0 (m + 1 + k) l}
    (h : x.2.1 (newCoord m k) = 0) :
    (squashTotal x).toInf = (squashTotal (dropNew x)).toInf := by
  refine Prod.ext ?_ (Prod.ext (funext fun j => ?_) rfl)
  · refine (extendZero_succ _ ?_).trans (congrArg (extendZero m) (funext fun i => ?_))
    · change squash (x.2.1 (newCoord m k)) = 0
      rw [h]
      exact zero_div _
    · simp [squashTotal, dropNew, skipNew]
  · simp [squashTotal, Total.toInf, dropNew, skipNew]

/-- A vector is vertical for the family with one more coordinate exactly when its new coordinate
vanishes and it is vertical for the family. -/
theorem TangSimplex.mem_verticalSpace_insertCoord {x : Total 0 (m + 1 + k) l}
    (hx : x ∈ σ.insertCoord.M) (u : (Fin 0 → ℝ) × (Fin (m + 1 + k) → ℝ)) :
    u ∈ verticalSpace σ.insertCoord.M x ↔
      (u.1, fun j => u.2 (skipNew m k j)) ∈ verticalSpace σ.M (dropNew x) ∧
        u.2 (newCoord m k) = 0 := by
  obtain ⟨-, c, F, -, hF, -⟩ := σ.submersion _ hx.1
  obtain ⟨-, c', F', -, hF', -⟩ := σ.insertCoord.submersion _ hx
  rw [verticalSpace, verticalSpace, Submodule.mem_comap, Submodule.mem_comap]
  constructor
  · intro hu
    have hx' : x.toAmbient ∈ Total.toAmbient '' σ.insertCoord.M := ⟨x, hx, rfl⟩
    rw [tangentSpace_eq_ker hF' hx'] at hu
    obtain ⟨γ, hγ, h0, hM⟩ := hF'.exists_curve hx' (LinearMap.mem_ker.1 hu)
    refine ⟨mem_tangentSpace_of_hasDerivAt
      ((Ambient.dropNew 0 m k l).hasFDerivAt.comp_hasDerivAt 0 hγ) ?_ ?_, ?_⟩
    · simp only [Function.comp_apply, h0]
      rfl
    · filter_upwards [hM] with t ht
      obtain ⟨y, hy, hyt⟩ := ht
      exact ⟨dropNew y, hy.1, (congrArg (Ambient.dropNew 0 m k l) hyt :)⟩
    · have h1 := (Ambient.newCoordL 0 m k l).hasFDerivAt.comp_hasDerivAt 0 hγ
      exact h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq <| by
        filter_upwards [hM] with t ht
        obtain ⟨y, hy, hyt⟩ := ht
        exact (congrArg (Ambient.newCoordL 0 m k l) hyt).symm.trans hy.2)
  · rintro ⟨hu, hu0⟩
    have hx' : (dropNew x).toAmbient ∈ Total.toAmbient '' σ.M := ⟨_, hx.1, rfl⟩
    rw [tangentSpace_eq_ker hF hx'] at hu
    obtain ⟨γ, hγ, h0, hM⟩ := hF.exists_curve hx' (LinearMap.mem_ker.1 hu)
    let J : Ambient 0 (m + k) l →L[ℝ] Ambient 0 (m + 1 + k) l :=
      (ContinuousLinearMap.id ℝ (Fin 0 → ℝ)).prodMap ((ContinuousLinearMap.pi fun i =>
        (insertSlot m k i).elim 0 fun j => ContinuousLinearMap.proj j).prodMap
          (ContinuousLinearMap.id ℝ (Fin (l + 1) → ℝ)))
    have hJ : ∀ (e : Ambient 0 (m + 1 + k) l), e.2.1 (newCoord m k) = 0 →
        J (Ambient.dropNew 0 m k l e) = e := fun e he => by
      refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
      rcases eq_newCoord_or_skipNew i with rfl | ⟨j, rfl⟩ <;> simp [J, Ambient.dropNew, he]
    have hv := J.hasFDerivAt.comp_hasDerivAt 0 hγ
    have e : J (LinearMap.prodMap LinearMap.id (LinearMap.inl ℝ _ (Fin (l + 1) → ℝ))
        (u.1, fun j => u.2 (skipNew m k j))) =
          LinearMap.prodMap LinearMap.id (LinearMap.inl ℝ _ (Fin (l + 1) → ℝ)) u :=
      hJ (LinearMap.prodMap LinearMap.id (LinearMap.inl ℝ _ (Fin (l + 1) → ℝ)) u) hu0
    rw [e] at hv
    refine mem_tangentSpace_of_hasDerivAt hv ?_ ?_
    · simp only [Function.comp_apply, h0]
      exact hJ x.toAmbient hx.2
    · filter_upwards [hM] with t ht
      obtain ⟨y, hy, hyt⟩ := ht
      let z : Total 0 (m + 1 + k) l :=
        (y.1, fun i => (insertSlot m k i).elim 0 y.2.1, y.2.2)
      have hz : dropNew z = y := Prod.ext rfl (Prod.ext (funext fun j => by simp [z, dropNew]) rfl)
      refine ⟨z, ⟨hz.symm ▸ hy, by simp [z]⟩, ?_⟩
      rw [Function.comp_apply, ← hyt]
      refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
      rcases eq_newCoord_or_skipNew i with rfl | ⟨j, rfl⟩ <;> simp [J, z, Total.toAmbient]

/-- A family with one more coordinate has the pieces of the family. -/
theorem TangSimplex.mem_piece_insertCoord
    (c' : ∀ i, Fin (((insertIndex m k).obj K) (Fin.castAdd k i)).len)
    (c : ∀ i, Fin (K (Fin.castAdd k i)).len)
    (hc : ∀ i : Fin m, (c' i.castSucc).val = (c i).val) {x : Total 0 (m + 1 + k) l}
    (hx : x ∈ σ.insertCoord.M) :
    x ∈ σ.insertCoord.piece c' ↔ dropNew x ∈ σ.piece c := by
  have hgap : ∀ (o : Option (Fin (m + k))) (j : Fin (m + k)) (_ : o = some j)
      (d' : Fin ((o.elim ((Functor.const _).obj ⦋1⦌)
        (Pi.eval fun _ : Fin (m + k) => SimplexCategory)).obj K).len) (d : Fin (K j).len),
      d'.val = d.val → ∀ (s : ExtSimplex l) (t : ℝ),
        ((insertAux K σ.I o).InGap d' s t ↔ (σ.I j).InGap d s t) := by
    rintro o j rfl d' d h s t
    rw [show d' = d from Fin.ext h]
    rfl
  have hold : ∀ i : Fin m,
      ((σ.insertCoord.I (Fin.castAdd k i.castSucc)).InGap (c' i.castSucc) x.2.2
          (x.2.1 (Fin.castAdd k i.castSucc)) ↔
        (σ.I (Fin.castAdd k i)).InGap (c i) x.2.2 ((dropNew x).2.1 (Fin.castAdd k i))) := fun i => by
    have hd : (dropNew x).2.1 (Fin.castAdd k i) = x.2.1 (Fin.castAdd k i.castSucc) := by
      simp [dropNew, skipNew]
    rw [hd]
    exact hgap _ _ (by simp) _ _ (hc i) _ _
  refine ⟨fun h => ⟨h.1.1, fun i => (hold i).1 (h.2 i.castSucc)⟩, fun h => ⟨hx, fun i => ?_⟩⟩
  induction i using Fin.lastCases with
  | cast i => exact (hold i).2 (h.2 i)
  | last =>
    obtain ⟨e, he, -⟩ := σ.insertCoord.existsUnique_piece hx
    have h1 : (((insertIndex m k).obj K) (Fin.castAdd k (Fin.last m))).len = 1 := by
      simp [insertIndex, selectIndex, Fin.lastCases_last]
    have : e (Fin.last m) = c' (Fin.last m) := Fin.ext (by
      have := (e (Fin.last m)).isLt
      have := (c' (Fin.last m)).isLt
      omega)
    exact this ▸ he.2 (Fin.last m)

/-- A family with one more coordinate has the same framed pieces in `ℝ^∞ × ℝ^k`. -/
theorem TangSimplex.graphInf_framedPiece_insertCoord
    (c' : ∀ i, Fin (((insertIndex m k).obj K) (Fin.castAdd k i)).len)
    (c : ∀ i, Fin (K (Fin.castAdd k i)).len)
    (hc : ∀ i : Fin m, (c' i.castSucc).val = (c i).val) :
    (σ.insertCoord.framedPiece c').graphInf = (σ.framedPiece c).graphInf := by
  ext z
  refine (TangSimplex.mem_graphInf_framedPiece _).trans
    (Iff.trans ?_ (TangSimplex.mem_graphInf_framedPiece _).symm)
  have hvec : ∀ (x : Total 0 (m + 1 + k) l) (u : (Fin (m + 1) → ℝ) × (Fin k → ℝ)),
      (((0 : Fin 0 → ℝ), fun j => (unsquashVec (squashTotal x).1 u).2 (skipNew m k j)) :
        (Fin 0 → ℝ) × (Fin (m + k) → ℝ)) =
      unsquashVec (squashTotal (dropNew x)).1 (fun i => u.1 i.castSucc, u.2) := by
    intro x u
    refine Prod.ext (Subsingleton.elim _ _) (funext fun j => ?_)
    induction j using Fin.addCases <;> simp [skipNew, squashTotal, dropNew]
  constructor
  · rintro ⟨⟨x, hx⟩, u, hxc, hu, rfl⟩
    rw [σ.mem_verticalSpace_insertCoord hx] at hu
    have hlast : u.1 (Fin.last m) = 0 := by
      have h := hu.2
      rw [show newCoord m k = Fin.castAdd k (Fin.last m) from rfl, unsquashVec_castAdd] at h
      exact (mul_eq_zero.1 h).resolve_left (deriv_unsquash_ne_zero (squash_sq_lt_one _))
    refine ⟨⟨dropNew x, hx.1⟩, (fun i => u.1 i.castSucc, u.2),
      (σ.mem_piece_insertCoord c' c hc hx).1 hxc, ?_, ?_⟩
    · have h := hu.1
      rwa [show (unsquashVec (squashTotal x).1 u).1 = 0 from Subsingleton.elim _ _, hvec] at h
    · refine Prod.ext (Prod.ext (toInf_squashTotal_of_newCoord hx.2).symm
        (Prod.ext (extendZero_succ _ hlast).symm rfl)) ?_
      refine congrArg (TotalSpace.mk' _ PUnit.unit) ?_
      rw [σ.tangentFrame_insertCoord, ← hvec]
      rfl
  · rintro ⟨⟨y, hy⟩, v, hyc, hv, rfl⟩
    let x : Total 0 (m + 1 + k) l := (y.1, fun i => (insertSlot m k i).elim 0 y.2.1, y.2.2)
    have hxy : dropNew x = y := Prod.ext rfl (Prod.ext (funext fun j => by simp [x, dropNew]) rfl)
    have hx : x ∈ σ.insertCoord.M := ⟨hxy.symm ▸ hy, by simp [x]⟩
    let u : (Fin (m + 1) → ℝ) × (Fin k → ℝ) := (Fin.snoc v.1 0, v.2)
    have hu : ((fun i => u.1 i.castSucc, u.2) : (Fin m → ℝ) × (Fin k → ℝ)) = v :=
      Prod.ext (funext fun i => by simp [u]) rfl
    refine ⟨⟨x, hx⟩, u, (σ.mem_piece_insertCoord c' c hc hx).2 (hxy.symm ▸ hyc), ?_, ?_⟩
    · rw [σ.mem_verticalSpace_insertCoord hx,
        show (unsquashVec (squashTotal x).1 u).1 = 0 from Subsingleton.elim _ _, hvec, hu, hxy]
      refine ⟨hv, ?_⟩
      rw [show newCoord m k = Fin.castAdd k (Fin.last m) from rfl, unsquashVec_castAdd]
      simp [u]
    · refine Prod.ext (Prod.ext ?_ (Prod.ext ((extendZero_succ _ (by simp [u])).trans
        (congrArg (extendZero m) (congrArg Prod.fst hu))) rfl)) ?_
      · exact (toInf_squashTotal_of_newCoord hx.2).trans (by rw [hxy]; rfl)
      · refine congrArg (TotalSpace.mk' _ PUnit.unit) ?_
        rw [σ.tangentFrame_insertCoord]
        refine Eq.trans (congrArg (σ.tangentFrame _) ((hvec x u).trans (by rw [hu, hxy]))) ?_
        exact congrArg (fun z : σ.M => σ.tangentFrame z (unsquashVec (squashTotal y).1 v))
          (Subtype.ext hxy)

/-- A tuple carried along an equality of indices is determined by its entries. -/
theorem map_eqToHom_bordTuple {X Y : SegalGamma × (Fin k → SimplexCategory)ᵒᵖ} (h : X = Y)
    {L : SimplexCategoryᵒᵖ}
    (p : ((Functor.uncurry.obj (PBordFrGamma k k)).obj X).obj L)
    (q : ((Functor.uncurry.obj (PBordFrGamma k k)).obj Y).obj L)
    (hI : ∀ j, HEq (p.1.1 j) (q.1.1 j))
    (hG : ∀ β, p.1.2 β = q.1.2 (Fin.cast (congrArg Prod.fst h) β)) :
    ((Functor.uncurry.obj (PBordFrGamma k k)).map (eqToHom h)).app L p = q := by
  subst h
  rw [eqToHom_refl, CategoryTheory.Functor.map_id]
  exact Subtype.ext (Prod.ext (funext fun j => eq_of_heq (hI j)) (funext hG))

/-- The intervals of the last `k` directions do not change. -/
theorem heq_insertIntervals (I : ∀ j, IntSimplex (K j).len l) (j : Fin k) :
    HEq (I (Fin.natAdd m j)) (insertIntervals K I (Fin.natAdd (m + 1) j)) := by
  have : ∀ (o : Option (Fin (m + k))), o = some (Fin.natAdd m j) →
      HEq (I (Fin.natAdd m j)) (insertAux K I o) := by
    rintro o rfl
    exact HEq.rfl
  exact this _ (by simp [insertSlot])

/-- The map to framed bordisms commutes with stabilisation. -/
theorem Tang.stabilisation_comp_toBord (m k : ℕ) :
    Tang.stabilisationDelooped m k ≫ Functor.whiskerLeft (insertIndex m k).op (Tang.toBord (m + 1) k) =
      Tang.toBord m k ≫
        eqToHom (insertIndex_comp_underlyingEm m (PBordFrGamma k k)).symm := by
  refine NatTrans.ext (funext fun K => NatTrans.ext (funext fun L =>
    ConcreteCategory.hom_ext _ _ fun σ => ?_))
  have hX : (deloopIndex m k).obj K =
      ((insertIndex m k).op ⋙ deloopIndex (m + 1) k).obj K :=
    (Functor.congr_obj (insertIndex_comp_deloopIndex m k) K).symm
  change TangSimplex.bordTuple (K := (insertIndex m k).obj K.unop)
      (TangSimplex.insertCoord (K := K.unop) σ) =
    ((eqToHom (insertIndex_comp_underlyingEm m (PBordFrGamma k k)).symm :
      underlyingEm m (PBordFrGamma k k) ⟶ _).app K).app L
        (TangSimplex.bordTuple (K := K.unop) σ)
  rw [eqToHom_app, show eqToHom
      (Functor.congr_obj (insertIndex_comp_underlyingEm m (PBordFrGamma k k)).symm K) =
    (Functor.uncurry.obj (PBordFrGamma k k)).map (eqToHom hX) from
      (eqToHom_map (Functor.uncurry.obj (PBordFrGamma k k)) hX).symm]
  refine (map_eqToHom_bordTuple hX (TangSimplex.bordTuple (K := K.unop) σ)
    (TangSimplex.bordTuple (K := (insertIndex m k).obj K.unop)
      (TangSimplex.insertCoord (K := K.unop) σ))
    (fun j => heq_insertIntervals σ.I j) fun β => ?_).symm
  let K' := (insertIndex m k).obj K.unop
  have h1 : ((headIndex (m + 1) k).obj K' (Fin.last m)).len = 1 := by
    simp [K', headIndex, insertIndex, selectIndex, Fin.lastCases_last]
  refine (TangSimplex.graphInf_framedPiece_insertCoord (K := K.unop) σ
    ((DeltaN.cellEquiv ((headIndex (m + 1) k).obj K')).symm
      (Fin.cast (congrArg Prod.fst hX) β)) _ fun i => ?_).symm
  have hdrop : (dropLastIndex m).obj ((headIndex (m + 1) k).obj K') =
      (headIndex m k).obj K.unop := by
    funext i
    simp [K', dropLastIndex, headIndex, insertIndex, selectIndex, Fin.addCases_left,
      Fin.lastCases_castSucc]
  generalize hc : (DeltaN.cellEquiv ((headIndex (m + 1) k).obj K')).symm
    (Fin.cast (congrArg Prod.fst hX) β) = c
  have hv := cellEquiv_val_dropLast h1 c
  rw [← hc, Equiv.apply_symm_apply, hc] at hv
  have key : ∀ (I : Fin m → SimplexCategory) (_ : (dropLastIndex m).obj
      ((headIndex (m + 1) k).obj K') = I) (b : Fin (DeltaN.numCells I)),
      b.val = (DeltaN.cellEquiv _ (fun i => c i.castSucc) :
        Fin (DeltaN.numCells ((dropLastIndex m).obj ((headIndex (m + 1) k).obj K')))).val →
      (c i.castSucc).val = ((DeltaN.cellEquiv I).symm b i).val := by
    rintro I rfl b hb
    exact (congrArg (fun e : DeltaN.Cell ((dropLastIndex m).obj ((headIndex (m + 1) k).obj K')) =>
      ((e i : Fin _) : ℕ)) ((congrArg (DeltaN.cellEquiv _).symm (Fin.ext hb)).trans
        ((DeltaN.cellEquiv _).symm_apply_apply _))).symm
  exact key _ hdrop β ((Fin.val_cast _ β).symm.trans hv :)

end HigherTangle
