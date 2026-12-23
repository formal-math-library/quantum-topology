/-
Framings with a map to a space form a right fibration over spaces with a trivial bundle.
-/
import Canon.Lemmas.Supplements.OverLink.TangentLift.Bundles

/-!
# The right fibration of framings with a map to a space

The functor that forgets framings and maps to `L` is a right fibration from the infinity-category of
locally compact spaces with a framing and a map to `L` to that of locally compact spaces with a
trivial bundle.

## Main results

* `Supplements.TangentLift.Fr.isRightFibration_forget`
-/

open CategoryTheory Topology Simplicial InfinityCat InfinityCat.OperadicNerve CoherentNerve
open FactorizationHomology FurtherTheory.OverLink HomotopicalAlgebra SSet.modelCategoryQuillen
open scoped NNReal unitInterval

noncomputable section

namespace Supplements.TangentLift.Fr

variable {n : ℕ} {L : Type} [TopologicalSpace L]

section Extend

variable {M N : Fr n L} {A : Type} [TopologicalSpace A] (g : C(A, M ⟶ N))
  (H : C(A × I, Bun.Hom (⟨M.base.space⟩ : Bun n) ⟨N.base.space⟩))
  (h : ∀ a, H (a, 0) = (Hom.map (g a), Hom.matrix (g a)))

/-- The change of the framing that a map of bundles asks for. -/
def change (q : (A × I) × M.base.space.carrier) : GLn n :=
  N.framing ((H q.1).1 q.2) * (H q.1).2 q.2 * (M.framing q.2)⁻¹

theorem continuous_change : Continuous (change H : (A × I) × M.base.space.carrier → GLn n) := by
  have h₁ : Continuous fun q : (A × I) × M.base.space.carrier => H q.1 :=
    H.continuous.comp continuous_fst
  exact ((N.framing.continuous.comp (continuous_eval.comp (h₁.fst.prodMk continuous_snd))).mul
    (continuous_eval.comp (h₁.snd.prodMk continuous_snd))).mul
      (M.framing.continuous.comp continuous_snd).inv

include h in
/-- At the time `0` the change of the framing is that of the given morphism. -/
theorem change_zero (a : A) (p : M.base.space.carrier) :
    change H ((a, 0), p) = Hom.twist (g a) (p, 1) := by
  rw [change, h]
  change N.framing _ * ((N.framing _)⁻¹ * Hom.twist (g a) (p, 1) * M.framing p) *
    (M.framing p)⁻¹ = _
  simp [mul_assoc]

/-- The paths of matrices of a family of morphisms, continued along a family of paths of maps of
bundles. -/
def twistFun (q : (A × I) × (M.base.space.carrier × I)) : GLn n :=
  change H ((q.1.1, q.1.2 * q.2.2), q.2.1) * (change H ((q.1.1, 0), q.2.1))⁻¹ *
    Hom.twist (g q.1.1) q.2

theorem continuous_twistFun : Continuous (twistFun g H) := by
  have h₁ : Continuous fun q : (A × I) × (M.base.space.carrier × I) => Hom.twist (g q.1.1) :=
    (continuous_subtype_val.comp (continuous_snd.comp g.continuous)).comp continuous_fst.fst
  exact (((continuous_change H).comp ((continuous_fst.fst.prodMk
    (continuous_fst.snd.mul continuous_snd.snd)).prodMk continuous_snd.fst)).mul
      ((continuous_change H).comp ((continuous_fst.fst.prodMk continuous_const).prodMk
        continuous_snd.fst)).inv).mul (continuous_eval.comp (h₁.prodMk continuous_snd))

include h in
theorem twistFun_one (q : A × I) (p : M.base.space.carrier) :
    twistFun g H (q, (p, 1)) = change H (q, p) := by
  rw [twistFun, change_zero g H h, mul_one, inv_mul_cancel_right]

/-- At the time `0` the continued paths are the given ones. -/
theorem twistFun_zero (a : A) (r : M.base.space.carrier × I) :
    twistFun g H ((a, 0), r) = Hom.twist (g a) r := by
  change change H ((a, 0 * r.2), r.1) * (change H ((a, 0), r.1))⁻¹ * _ = _
  rw [zero_mul, mul_inv_cancel, one_mul]

/-- The maps of spaces of a family of morphisms, with the homotopies. -/
abbrev baseFamily : C(A, M.base ⟶ N.base) :=
  ⟨fun a => Hom.base (g a), continuous_fst.comp g.continuous⟩

/-- The maps of spaces of a family of maps of bundles. -/
abbrev mapFamily : C(A × I, C(M.base.space.carrier, N.base.space.carrier)) :=
  ⟨fun q => (H q).1, continuous_fst.comp H.continuous⟩

include h in
theorem mapFamily_zero (a : A) : mapFamily H (a, 0) = LCOver.Hom.map (baseFamily g a) :=
  congrArg Prod.fst (h a)

/-- A family of morphisms, continued along a family of paths of maps of bundles. -/
def extend (q : A × I) : M ⟶ N :=
  (LCOver.extend (baseFamily g) (mapFamily H) (mapFamily_zero g H h) q,
    ⟨⟨fun r => twistFun g H (q, r), (continuous_twistFun g H).comp (.prodMk_right q)⟩, fun p => by
      change change H ((q.1, q.2 * 0), p) * (change H ((q.1, 0), p))⁻¹ *
        Hom.twist (g q.1) (p, 0) = 1
      rw [mul_zero, mul_inv_cancel, one_mul, Hom.twist_zero]⟩)

/-- The continued family is continuous. -/
theorem continuous_extend : Continuous (extend g H h) :=
  (LCOver.continuous_extend _ _ _).prodMk (Continuous.subtype_mk
    (ContinuousMap.continuous_of_continuous_uncurry
      (fun q : A × I => (⟨fun r => twistFun g H (q, r), (continuous_twistFun g H).comp
        (.prodMk_right q)⟩ : C(M.base.space.carrier × I, GLn n))) (continuous_twistFun g H)) _)

/-- At the time `0` the continued family is the given one. -/
theorem extend_zero (a : A) : extend g H h (a, 0) = g a :=
  Prod.ext (LCOver.extend_zero _ _ (mapFamily_zero g H h) a)
    (Subtype.ext (ContinuousMap.ext fun r => twistFun_zero g H a r))

/-- The continued family lies over the paths of maps of bundles. -/
theorem map_extend (q : A × I) :
    ((Hom.map (extend g H h q), Hom.matrix (extend g H h q)) :
      Bun.Hom (⟨M.base.space⟩ : Bun n) ⟨N.base.space⟩) = H q := by
  refine Prod.ext rfl (ContinuousMap.ext fun p => ?_)
  change (N.framing ((H q).1 p))⁻¹ * twistFun g H (q, (p, 1)) * M.framing p = (H q).2 p
  rw [twistFun_one g H h, change]
  simp [mul_assoc]

end Extend

/-- The map of bundles of a morphism depends continuously on it. -/
theorem continuous_map (M N : Fr n L) : Continuous fun f : M ⟶ N =>
    ((Hom.map f, Hom.matrix f) : Bun.Hom (⟨M.base.space⟩ : Bun n) ⟨N.base.space⟩) := by
  have h₁ : Continuous fun f : M ⟶ N => Hom.map f :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
  have h₂ : Continuous fun f : M ⟶ N => Hom.twist f := continuous_subtype_val.comp continuous_snd
  refine h₁.prodMk (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
  exact ((N.framing.continuous.comp (continuous_eval.comp ((h₁.comp continuous_fst).prodMk
    continuous_snd))).inv.mul (continuous_eval.comp ((h₂.comp continuous_fst).prodMk
      (continuous_snd.prodMk continuous_const)))).mul (M.framing.continuous.comp continuous_snd)

/-- **A path of maps of bundles lifts to morphisms.** -/
theorem isSerreFibration_map (M N : Fr n L) : DeltaGeneratedQuillen.IsSerreFibration
    (⟨fun f => (Hom.map f, Hom.matrix f), continuous_map M N⟩ :
      C(M ⟶ N, Bun.Hom (⟨M.base.space⟩ : Bun n) ⟨N.base.space⟩)) := by
  intro k g H h
  exact ⟨⟨extend g H h, continuous_extend g H h⟩, extend_zero g H h,
    ContinuousMap.ext fun q => map_extend g H h q⟩

variable (n L) in
/-- The simplicial functor that forgets the framings and the maps to `L`. -/
abbrev forgetFunctor : EnrichedFunctor SSet.{0} (Obj n L) (Bun.Obj n) :=
  Objects.functor (forget n L) continuous_map

/-- To forget framings and maps is a Kan fibration on mapping objects. -/
theorem fibration_forgetFunctor_map (M N : Obj n L) : Fibration ((forgetFunctor n L).map M N) :=
  StableMappingClass.FibreTransfer.fibration_toSSet_map _ (isSerreFibration_map M.fr N.fr)

/-- The framing and the map to `L` pulled back along a map of bundles. -/
def pull (N : Fr n L) {X : LCSpace} (φ : Bun.Hom (⟨X⟩ : Bun n) ⟨N.base.space⟩) : Fr n L where
  base := ⟨X, N.base.toBase.comp φ.1⟩
  framing := N.framing.comp φ.1 * φ.2

/-- The morphism from the pulled back framing. -/
def pullHom (N : Fr n L) {X : LCSpace} (φ : Bun.Hom (⟨X⟩ : Bun n) ⟨N.base.space⟩) :
    N.pull φ ⟶ N :=
  strict φ.1 fun _ => rfl

/-- The morphism from the pulled back framing lies over the map of bundles. -/
theorem matrix_pullHom (N : Fr n L) {X : LCSpace}
    (φ : Bun.Hom (⟨X⟩ : Bun n) ⟨N.base.space⟩) : Hom.matrix (N.pullHom φ) = φ.2 :=
  ContinuousMap.ext fun p => (matrix_strict _ _ p).trans (inv_mul_cancel_left _ (φ.2 p))

/-- The pulled back framing as an object of the simplicial category. -/
def Obj.pull (N : Obj n L) {X : LCSpace} (φ : Bun.Hom (⟨X⟩ : Bun n) ⟨N.fr.base.space⟩) : Obj n L :=
  N.fr.pull φ

/-- The morphism from the pulled back framing in the simplicial category. -/
def Obj.pullHom (N : Obj n L) {X : LCSpace} (φ : Bun.Hom (⟨X⟩ : Bun n) ⟨N.fr.base.space⟩) :
    N.pull φ ⟶ N :=
  N.fr.pullHom φ

section Factor

variable {N : Obj n L} {X : LCSpace} {φ : Bun.Hom (⟨X⟩ : Bun n) ⟨N.fr.base.space⟩} {Z : Obj n L}

theorem length_comp_pullHom (y : Z ⟶ N.pull φ) :
    LCOver.Hom.length (Hom.base (y ≫ N.pullHom φ)) = LCOver.Hom.length (Hom.base y) :=
  add_zero _

theorem path_comp_pullHom (y : Z ⟶ N.pull φ) :
    LCOver.Hom.path (Hom.base (y ≫ N.pullHom φ)) = LCOver.Hom.path (Hom.base y) :=
  LCOver.path_comp_ofStrict (M := (N.fr.pull φ).base) (N := N.fr.base) φ.1 (fun _ => rfl)
    (Hom.base y)

theorem twist_comp_pullHom (y : Z ⟶ N.pull φ) : Hom.twist (y ≫ N.pullHom φ) = Hom.twist y :=
  one_mul (Hom.twist y)

/-- A morphism to `N` whose map of bundles factors over `φ`, as a morphism to the pulled back
framing. -/
def factor (f : Z ⟶ N) (u : C(Z.fr.base.space.carrier, X.carrier)) (hu : Hom.map f = φ.1.comp u) :
    Z ⟶ N.pull φ :=
  (LCOver.factor (M := (N.fr.pull φ).base) φ.1 (fun _ => rfl) (Hom.base f) u hu, f.2)

end Factor

/-- The morphism from a pulled back framing has a Cartesian edge. -/
theorem isCartesianEdge_pullHom (N : Obj n L) {X : LCSpace}
    (φ : Bun.Hom (⟨X⟩ : Bun n) ⟨N.fr.base.space⟩) :
    SSet.IsCartesianEdge (mapOfEnriched (forgetFunctor n L)) (nerveEdge (N.pullHom φ)).edge := by
  refine Objects.isCartesianEdge_nerveEdge (forget n L) continuous_map fibration_forgetFunctor_map
    (N.pullHom φ) (fun Z y y' h₁ h₂ => ?_) fun Z => ⟨fun q => factor q.1.1 q.1.2.1
        (congrArg Prod.fst q.2), ?_, fun q => ⟨?_, ?_⟩⟩
  · have h₃ : Hom.map y = Hom.map y' := congrArg
      (fun k : (forget n L).obj Z ⟶ (forget n L).obj (N.pull φ) => Bun.Hom.map k) h₁
    refine Prod.ext (LCOver.Hom.ext h₃ ?_ ?_) (Subtype.ext ?_)
    · exact (length_comp_pullHom y).symm.trans ((congrArg (fun k => LCOver.Hom.length
        (Hom.base k)) h₂).trans (length_comp_pullHom y'))
    · exact (path_comp_pullHom y).symm.trans ((congrArg (fun k => LCOver.Hom.path
        (Hom.base k)) h₂).trans (path_comp_pullHom y'))
    · exact (twist_comp_pullHom y).symm.trans ((congrArg Hom.twist h₂).trans
        (twist_comp_pullHom y'))
  · have hq : Continuous fun q :
        {q : (Z ⟶ N) × ((forget n L).obj Z ⟶ (forget n L).obj (N.pull φ)) //
          (forget n L).map q.1 = q.2 ≫ (forget n L).map (N.pullHom φ)} => q.1 :=
      continuous_subtype_val
    have hb := continuous_subtype_val.comp (continuous_fst.comp hq.fst)
    exact Continuous.prodMk (Continuous.subtype_mk
      ((continuous_fst.comp hq.snd).prodMk hb.snd) _) (continuous_snd.comp hq.fst)
  · refine Prod.ext rfl (ContinuousMap.ext fun p => ?_)
    have h : (N.fr.framing (Hom.map q.1.1 p))⁻¹ * Hom.twist q.1.1 (p, 1) *
        (Obj.fr Z).framing p =
        Hom.matrix (N.fr.pullHom φ) (q.1.2.1 p) * q.1.2.2 p :=
      DFunLike.congr_fun (congrArg Prod.snd q.2) p
    have h' : Hom.map q.1.1 p = φ.1 (q.1.2.1 p) := DFunLike.congr_fun (congrArg Prod.fst q.2) p
    rw [matrix_pullHom, h'] at h
    change (N.fr.framing (φ.1 (q.1.2.1 p)) * φ.2 (q.1.2.1 p))⁻¹ * Hom.twist q.1.1 (p, 1) *
      (Obj.fr Z).framing p = _
    rw [mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc _ _ ((Obj.fr Z).framing p), h]
    exact inv_mul_cancel_left _ _
  · refine Prod.ext (LCOver.Hom.ext (congrArg Prod.fst q.2).symm ?_ ?_) (Subtype.ext ?_)
    · exact length_comp_pullHom _
    · exact path_comp_pullHom _
    · exact twist_comp_pullHom _

section Cartesian

variable {X : LCSpace} {f g : C(X.carrier, L)} {A B : C(X.carrier, GLn n)}
  (i : (⟨⟨X, f⟩, A⟩ : Fr n L) ⟶ ⟨⟨X, g⟩, B⟩)

/-- The homotopy of a morphism. -/
abbrev homotopy : (⟨X, f⟩ : LCOver L) ⟶ ⟨X, g⟩ := Hom.base i

/-- The matrices of a morphism. -/
abbrev matrices : C(X.carrier × I, GLn n) := Hom.twist i

/-- The inverse of a morphism over the identity: the homotopy is reversed and the matrices are
inverted. -/
def reverse (hi : LCOver.Hom.map (homotopy i) = .id X.carrier) :
    (⟨⟨X, g⟩, B⟩ : Fr n L) ⟶ ⟨⟨X, f⟩, A⟩ :=
  (LCOver.reverse (homotopy i) hi, ⟨(matrices i)⁻¹, fun p =>
    (congrArg (·⁻¹) (Hom.twist_zero i p)).trans inv_one⟩)

theorem joined_comp_reverse (hi : LCOver.Hom.map (homotopy i) = .id X.carrier) :
    Joined (𝟙 (⟨⟨X, f⟩, A⟩ : Fr n L)) (i ≫ reverse i hi) := by
  have h := (LCOver.joined_comp_reverse (homotopy i) hi).map
    (continuous_id.prodMk (continuous_const (y := (⟨1, fun _ => rfl⟩ : Twist n X))))
  have h' : (i ≫ reverse i hi : (⟨⟨X, f⟩, A⟩ : Fr n L) ⟶ ⟨⟨X, f⟩, A⟩) =
      (homotopy i ≫ LCOver.reverse (homotopy i) hi, (⟨1, fun _ => rfl⟩ : Twist n X)) := by
    refine Prod.ext rfl (Subtype.ext (ContinuousMap.ext fun p => ?_))
    change (matrices i (LCOver.Hom.map (homotopy i) p.1, p.2))⁻¹ * matrices i p = 1
    rw [hi]
    exact inv_mul_cancel _
  rw [h']
  exact h

theorem reverse_reverse (hi : LCOver.Hom.map (homotopy i) = .id X.carrier) :
    reverse (reverse i hi) rfl = i :=
  Prod.ext (LCOver.reverse_reverse (homotopy i) hi) (Subtype.ext (inv_inv (matrices i)))

end Cartesian

/-- All morphisms have Cartesian edges. -/
theorem isCartesianEdge {M N : Obj n L} (e : M ⟶ N) :
    SSet.IsCartesianEdge (mapOfEnriched (forgetFunctor n L)) (nerveEdge e).edge := by
  let φ : Bun.Hom (⟨M.fr.base.space⟩ : Bun n) ⟨N.fr.base.space⟩ := (Hom.map e, Hom.matrix e)
  let b : M.fr.base ⟶ N.fr.base := Hom.base e
  let i : M ⟶ N.pull φ := (⟨(.id M.fr.base.space.carrier, LCOver.Hom.length b, LCOver.Hom.path b),
    LCOver.Hom.path_zero b, LCOver.Hom.path_of_le b⟩, e.2)
  have he : i ≫ N.pullHom φ = e :=
    Prod.ext (LCOver.Hom.ext rfl (length_comp_pullHom i) (path_comp_pullHom i))
      (Subtype.ext (twist_comp_pullHom i))
  have hG := fibration_forgetFunctor_map (n := n) (L := L)
  rw [← he]
  refine isCartesianEdge_nerveEdge_comp (X := M) (Y := N.pull φ) (Z := N) hG i (N.pullHom φ) ?_
    (isCartesianEdge_pullHom N φ)
  refine InfinityCat.isCartesianEdge_of_isInvertibleEdge (innerFibration_mapOfEnriched _ hG) _ ?_
  refine Objects.isInvertibleEdge_nerveEdge _ (reverse i rfl) (joined_comp_reverse i rfl) ?_
  exact (congrArg (fun k => Joined (𝟙 (N.fr.pull φ)) (reverse i rfl ≫ k))
    (reverse_reverse i rfl)).mp (joined_comp_reverse (reverse i rfl) rfl)

/-- The morphism from the pulled back framing lies over the map of bundles. -/
theorem map_pullHom (N : Obj n L) (Z : Bun.Obj n) (φ : Z ⟶ (forget n L).obj N) :
    (forget n L).map (N.pullHom (X := Bun.space Z) φ) = φ :=
  Prod.ext rfl (matrix_pullHom N.fr (X := Bun.space Z) φ)

variable (n L) in
/-- **Framings with a map to `L` form a right fibration** over spaces with a trivial bundle. -/
theorem isRightFibration_forget : IsRightFibration (mapOfEnriched (forgetFunctor n L)) :=
  isRightFibration_mapOfEnriched fibration_forgetFunctor_map
    (fun N Z φ => ⟨N.pull (X := Bun.space Z) φ, N.pullHom φ, rfl,
      (Objects.underlying_functor_map _ _ _).trans
        ((map_pullHom N Z φ).trans (Category.id_comp φ).symm)⟩) fun _ _ => isCartesianEdge

end Supplements.TangentLift.Fr

end
