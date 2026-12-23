import Canon.Lemmas.ChainFactorization.CubeAlgebras
import Canon.Lemmas.FurtherTheory.DefectTriples.CoCartesianPairsRight
import Canon.Lemmas.FurtherTheory.SetCentres.CoCartesianPoints
import Canon.Lemmas.FurtherTheory.SetCentres.KeepMember
import Canon.Lemmas.FurtherTheory.SetCentres.PartAtPoint
import Canon.Models.FurtherTheory.SetCentres.EqualAtPoint
import Canon.Models.FoundationalLemmas.FamilyPushforward

/-!
# Families of actions in sets read on intervals and points

A family of functors of two variables in sets, the families of colours and the unions of points,
is read on unions of intervals and unions of points in two ways: with the intervals as colours, or
with the products of intervals and points as colours and one point.  The two agree up to natural
equivalence.

## Main results

* `FurtherTheory.SetCentres.areNaturallyEquivalentOver_readings`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  ChainFactorization FactorizationHomology

noncomputable section

namespace FurtherTheory.SetCentres

/-- A pair of an edge and a morphism goes to a coCartesian edge when both do. -/
theorem isCoCartesianEdge_pairEdge {T : SSet.{1}} {J : Type 1} [Category.{0} J]
    {Φ : T ⊗ nerve J ⟶ nerve TypeProd} {t t' : T _⦋0⦌} {e : Edge t t'} {i j : J} {f : i ⟶ j}
    (h : IsCoCartesianEdge TypeProd.proj (Φ.app _ (pairEdge e (𝟙 i)).edge))
    (h' : IsCoCartesianEdge TypeProd.proj (Φ.app _ (pairEdge (Edge.id t') f).edge)) :
    IsCoCartesianEdge TypeProd.proj (Φ.app _ (pairEdge e f).edge) := by
  have key : pairMap Φ e (𝟙 i) ≫ pairMap Φ (Edge.id t') f = pairMap Φ e f :=
    (pairMap_comp Φ (Edge.CompStruct.compId e) (𝟙 i) f).trans
      (congrArg (pairMap Φ e) (Category.id_comp f))
  have hb : ∀ k, Function.Bijective ((pairMap Φ e f).map k) := fun k => key ▸
    (FoundationalLemmas.bijective_comp_map_iff (pairMap Φ e (𝟙 i)) (pairMap Φ (Edge.id t') f) k
      fun j _ => bijective_pairMap h j).2 (bijective_pairMap h' k)
  have e' : ComposableArrows.mk₁ (pairMap Φ e f) = Φ.app _ (pairEdge e f).edge :=
    (nerve.mk₁_homEquiv_apply ((pairEdge e f).map Φ)).trans (ComposableArrows.mk₁_hom _)
  exact e' ▸ TypeProd.isCoCartesianEdge_of_bijective _ hb

/-- A way to read pairs of unions of intervals and unions of points as families of colours and
unions of points. -/
structure IsReading (m : (cubeFamilies.{1} 1 : SSet.{1}) ⊗ (cubeFamilies.{1} 0 : SSet.{1}) ⟶
    nerve ModuleFamily.{1} ⊗ (cubeFamilies.{1} 0 : SSet.{1})) : Prop where
  /-- It lies over the smash products. -/
  over : m ≫ smashProj moduleEnvelope (cubeFamilies.proj.{1} 0) =
    smashProj (cubeFamilies.proj 1) (cubeFamilies.proj 0)
  /-- It is symmetric monoidal in the unions of intervals. -/
  left (e : (cubeFamilies.{1} 1 : SSet.{1}) _⦋1⦌) (x : (cubeFamilies.{1} 0 : SSet.{1}) _⦋0⦌) :
    IsCoCartesianEdge (cubeFamilies.proj 1) e →
      IsCoCartesianEdge moduleEnvelope
          (m.app _ (e, (cubeFamilies.{1} 0 : SSet.{1}).σ 0 x)).1 ∧
        IsCoCartesianEdge (cubeFamilies.proj 0)
          (m.app _ (e, (cubeFamilies.{1} 0 : SSet.{1}).σ 0 x)).2
  /-- It is symmetric monoidal in the unions of points. -/
  right (x : (cubeFamilies.{1} 1 : SSet.{1}) _⦋0⦌) (e : (cubeFamilies.{1} 0 : SSet.{1}) _⦋1⦌) :
    IsCoCartesianEdge (cubeFamilies.proj 0) e →
      IsCoCartesianEdge moduleEnvelope
          (m.app _ ((cubeFamilies.{1} 1 : SSet.{1}).σ 0 x, e)).1 ∧
        IsCoCartesianEdge (cubeFamilies.proj 0)
          (m.app _ ((cubeFamilies.{1} 1 : SSet.{1}).σ 0 x, e)).2

/-- Degenerate edges of families of unions of cubes are coCartesian. -/
theorem isCoCartesianEdge_cubeFamilies_σ {n : ℕ} (x : (cubeFamilies.{1} n : SSet.{1}) _⦋0⦌) :
    IsCoCartesianEdge (cubeFamilies.proj n) ((cubeFamilies.{1} n : SSet.{1}).σ 0 x) :=
  isCoCartesianEdge_σ_zero (isCoCartesianFibration_cubeFamilies n).1 x

/-- The intervals as colours. -/
theorem isReading_intervals : IsReading (intervalModules ▷ (cubeFamilies.{1} 0 : SSet.{1})) where
  over := by
    rw [← intervalModules_comp_moduleEnvelope]
    rfl
  left e x he := ⟨isCoCartesianEdge_intervalModules e he, isCoCartesianEdge_cubeFamilies_σ x⟩
  right x e he := ⟨isCoCartesianEdge_intervalModules _ (isCoCartesianEdge_cubeFamilies_σ x), he⟩

/-- The edges at one point are coCartesian. -/
theorem isCoCartesianEdge_const_point (e : (cubeFamilies.{1} 1 : SSet.{1}) _⦋1⦌) :
    IsCoCartesianEdge (cubeFamilies.proj.{1} 0) ((SSet.const (cubesVertex fun _ : Fin 1 => 1) :
      (cubeFamilies.{1} 1 : SSet.{1}) ⟶ (cubeFamilies.{1} 0 : SSet.{1})).app (op ⦋1⦌) e) :=
  (congrArg (IsCoCartesianEdge (cubeFamilies.proj 0))
    (const_app_one (cubesVertex fun _ : Fin 1 => 1) e)).mpr (isCoCartesianEdge_cubeFamilies_σ _)

/-- The products of intervals and points as colours, and one point. -/
theorem isReading_products : IsReading (cubesProduct (Nat.add_comm 1 0) ≫ intervalsAtPoint) where
  over := by
    rw [Category.assoc, intervalsAtPoint_comp_smashProj, cubesProduct_comp_proj]
  left e x he := ⟨isCoCartesianEdge_intervalModules _ (isCoCartesianEdge_cubesProduct_σ _ e he x),
    isCoCartesianEdge_const_point _⟩
  right x e he := ⟨isCoCartesianEdge_intervalModules _
    (isCoCartesianEdge_cubesProduct_σ_left _ x e he), isCoCartesianEdge_const_point _⟩

/-- At one point the two readings agree. -/
theorem readings_eq_at_point :
    lift (𝟙 _) (SSet.const (cubesVertex fun _ : Fin 1 => 1)) ≫
        intervalModules ▷ (cubeFamilies.{1} 0 : SSet.{1}) =
      lift (𝟙 _) (SSet.const (cubesVertex fun _ : Fin 1 => 1)) ≫
        cubesProduct (Nat.add_comm 1 0) ≫ intervalsAtPoint := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [lift_whiskerRight, lift_fst, Category.id_comp, Category.assoc, Category.assoc, lift_fst,
      cubesProduct_point_comp]
  · rw [lift_whiskerRight, lift_snd, Category.assoc, Category.assoc, lift_snd, comp_const,
      comp_const]

/-- Every vertex is a family of unions of cubes. -/
theorem exists_rectNerve_eq {n : ℕ} (x : (cubeFamilies.{1} n : SSet.{1}) _⦋0⦌) :
    ∃ X : RectFam.{1} n, (rectNerve n).app (op ⦋0⦌) (nerveEquiv.symm X) = x := by
  obtain ⟨m, k, rfl⟩ := exists_eq_cubesVertex x
  exact ⟨RectFam.cubes k, rfl⟩

/-- A coCartesian edge that keeps only the member with a given index. -/
theorem exists_keepEdge {n : ℕ} (x : (cubeFamilies.{1} n : SSet.{1}) _⦋0⦌)
    (a : Fin (nerveEquiv (C := FinPtd.{1}) ((cubeFamilies.proj n).app _ x)).card) :
    ∃ (x' : (cubeFamilies.{1} n : SSet.{1}) _⦋0⦌) (e : Edge x x'),
      (nerveEquiv (C := FinPtd.{1}) ((cubeFamilies.proj n).app _ x')).card = 1 ∧
        (∀ a', indexMap (cubeFamilies.proj n) e a' ≠ none ↔ a' = a) ∧
          IsCoCartesianEdge (cubeFamilies.proj n) e.edge := by
  obtain ⟨X, rfl⟩ := exists_rectNerve_eq x
  have key : ∀ {A : nerve (RectFam.{1} n) ⟶ NFin.{1}} (_ : A = nerveMap (RectFam.index n))
      (a : Fin (nerveEquiv (C := FinPtd.{1}) (A.app (op ⦋0⦌) (nerveEquiv.symm X))).card),
      ∃ (X' : RectFam.{1} n) (g : X ⟶ X'),
        (nerveEquiv (C := FinPtd.{1}) (A.app (op ⦋0⦌) (nerveEquiv.symm X'))).card = 1 ∧
          (∀ a', indexMap A (nerve.edgeMk g) a' ≠ none ↔ a' = a) ∧ rectCoCartesian n g := by
    rintro _ rfl a
    obtain ⟨X', g, hX, hg, hgc⟩ := exists_keepMember X a
    refine ⟨X', g, hX, fun a' => ?_, hgc⟩
    exact (congrArg (fun φ : Fin _ → Option (Fin _) => φ a' ≠ none)
      (nerve.homEquiv_edgeMk_map_nerveMap g (RectFam.index n))).to_iff.trans (hg a')
  obtain ⟨X', g, hX, hg, hgc⟩ := key (rectNerve_comp_proj n) a
  exact ⟨_, (nerve.edgeMk g).map (rectNerve n), hX, hg, hgc⟩

/-- An edge from the family without members. -/
theorem exists_edge_from_empty {n : ℕ} (x : (cubeFamilies.{1} n : SSet.{1}) _⦋0⦌) :
    ∃ (x₀ : (cubeFamilies.{1} n : SSet.{1}) _⦋0⦌) (_ : Edge x₀ x),
      (nerveEquiv (C := FinPtd.{1}) ((cubeFamilies.proj n).app _ x₀)).card = 0 := by
  obtain ⟨X, rfl⟩ := exists_rectNerve_eq x
  let g : RectFam.cubes (fun i : Fin 0 => i.elim0) ⟶ X :=
    ⟨⟨fun i : Fin 0 => i.elim0, fun i : Fin 0 => i.elim0⟩, fun i : Fin 0 => i.elim0⟩
  refine ⟨_, (nerve.edgeMk g).map (rectNerve n), ?_⟩
  exact congrArg (fun A : nerve (RectFam.{1} n) ⟶ NFin.{1} => (nerveEquiv (C := FinPtd.{1})
    (A.app (op ⦋0⦌) (nerveEquiv.symm (RectFam.cubes (fun i : Fin 0 => i.elim0))))).card)
      (rectNerve_comp_proj n)

variable {C : SSet.{1}}
  {S : C ⟶ (ihom (nerve ModuleFamily.{1} ⊗ (cubeFamilies.{1} 0 : SSet.{1}))).obj (nerve TypeProd)}
  (hS : Subcomplex.range S ≤ FunBitensor moduleEnvelope (cubeFamilies.proj.{1} 0) TypeProd.proj)

include hS in
/-- A family of functors of two variables lies over the smash product. -/
theorem uncurry_family_comp_proj : MonoidalClosed.uncurry S ≫ TypeProd.proj =
    fst _ _ ≫ smashProj moduleEnvelope (cubeFamilies.proj.{1} 0) := by
  have h := uncurry_sections_comp (Subcomplex.lift S (hS.trans inf_le_left))
  rwa [Subcomplex.lift_ι] at h

include hS in
/-- A family of functors of two variables sends pairs of coCartesian edges to such edges. -/
theorem isCoCartesianEdge_uncurry_family (B : C _⦋0⦌) (e : (nerve ModuleFamily.{1}) _⦋1⦌)
    (e' : (cubeFamilies.{1} 0 : SSet.{1}) _⦋1⦌) (he : IsCoCartesianEdge moduleEnvelope e)
    (he' : IsCoCartesianEdge (cubeFamilies.proj.{1} 0) e') :
    IsCoCartesianEdge TypeProd.proj
      ((MonoidalClosed.uncurry S).app (op ⦋1⦌) ((e, e'), C.σ 0 B)) := by
  have h := (vertex_mem_fullSubcomplex_iff _).1 (hS _ ⟨B, rfl⟩).2 e e' he he'
  rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry] at h
  have hc : (SSet.const B : nerve ModuleFamily.{1} ⊗ (cubeFamilies.{1} 0 : SSet.{1}) ⟶ C).app
      (op ⦋1⦌) (e, e') = C.σ 0 B := const_app_one B _
  exact (congrArg (fun z => IsCoCartesianEdge TypeProd.proj
    ((MonoidalClosed.uncurry S).app (op ⦋1⦌) ((e, e'), z))) hc).mp h

/-- A family of functors of two variables, read on unions of intervals and points. -/
def readMap (S : C ⟶ (ihom (nerve ModuleFamily.{1} ⊗ (cubeFamilies.{1} 0 : SSet.{1}))).obj
      (nerve TypeProd))
    (m : (cubeFamilies.{1} 1 : SSet.{1}) ⊗ (cubeFamilies.{1} 0 : SSet.{1}) ⟶
      nerve ModuleFamily.{1} ⊗ (cubeFamilies.{1} 0 : SSet.{1})) :
    ((cubeFamilies.{1} 1 : SSet.{1}) ⊗ C) ⊗ nerve (RectFam.{1} 0) ⟶ nerve TypeProd :=
  lift (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ rectNerve 0) ≫ m) (fst _ _ ≫ snd _ _) ≫
    MonoidalClosed.uncurry S

variable {m : (cubeFamilies.{1} 1 : SSet.{1}) ⊗ (cubeFamilies.{1} 0 : SSet.{1}) ⟶
  nerve ModuleFamily.{1} ⊗ (cubeFamilies.{1} 0 : SSet.{1})} (hm : IsReading m)

include hS hm

/-- A reading lies over the smash product. -/
theorem readMap_comp_proj : readMap S m ≫ TypeProd.proj =
    smashProj (fst _ C ≫ cubeFamilies.proj.{1} 1) (nerveMap (RectFam.index 0)) := by
  rw [readMap, Category.assoc, uncurry_family_comp_proj hS, lift_fst_assoc, Category.assoc, hm.over,
    ← rectNerve_comp_proj 0]
  rfl

/-- A reading is symmetric monoidal in the unions of points. -/
theorem isCoCartesianEdge_readMap_right (t : ((cubeFamilies.{1} 1 : SSet.{1}) ⊗ C : SSet.{1}) _⦋0⦌)
    {K K' : RectFam.{1} 0} (f : K ⟶ K') (hf : rectCoCartesian 0 f) :
    IsCoCartesianEdge TypeProd.proj ((readMap S m).app _ (pairEdge (Edge.id t) f).edge) :=
  isCoCartesianEdge_uncurry_family hS t.2 _ _ (hm.right t.1 _ hf).1 (hm.right t.1 _ hf).2

/-- A reading is symmetric monoidal in the unions of intervals. -/
theorem isCoCartesianEdge_readMap_left {x x' : (cubeFamilies.{1} 1 : SSet.{1}) _⦋0⦌} (e : Edge x x')
    (he : IsCoCartesianEdge (cubeFamilies.proj 1) e.edge) (B : C _⦋0⦌) (K : RectFam.{1} 0) :
    IsCoCartesianEdge TypeProd.proj ((readMap S m).app (op ⦋1⦌)
      ((e.edge, C.σ 0 B), (nerve.edgeMk (𝟙 K)).edge)) := by
  have h : (rectNerve 0).app (op ⦋1⦌) (nerve.edgeMk (𝟙 K)).edge =
      (cubeFamilies.{1} 0 : SSet.{1}).σ 0 ((rectNerve 0).app (op ⦋0⦌) (nerveEquiv.symm K)) :=
    (congrArg (fun e => (rectNerve 0).app (op ⦋1⦌) (Edge.edge e)) (nerve.edgeMk_id K)).trans
      (σ_naturality_apply _ 0 _)
  exact (congrArg (fun z => IsCoCartesianEdge TypeProd.proj ((MonoidalClosed.uncurry S).app (op ⦋1⦌)
    (m.app (op ⦋1⦌) (e.edge, z), C.σ 0 B))) h).mpr (isCoCartesianEdge_uncurry_family hS B _ _
      (hm.left e.edge _ he).1 (hm.left e.edge _ he).2)

/-- Every member of a value of a reading is detected. -/
theorem detects_readMap (t : ((cubeFamilies.{1} 1 : SSet.{1}) ⊗ C : SSet.{1}) _⦋0⦌)
    (K : RectFam.{1} 0) (i) : Detects (readMap S m) t K i := by
  refine exists_detects (readMap_comp_proj hS hm) t K (fun a b => ?_) i
  obtain ⟨x', e, hx, he, hec⟩ := exists_keepEdge t.1 a
  obtain ⟨K', g, hK, hg, hgc⟩ := exists_keepMember K b
  let e' : Edge (X := (cubeFamilies.{1} 1 : SSet.{1}) ⊗ C) t (x', t.2) :=
    Edge.mk (e.edge, C.σ 0 t.2) (Prod.ext e.src_eq (Edge.id t.2).src_eq)
      (Prod.ext e.tgt_eq (Edge.id t.2).tgt_eq)
  exact ⟨(x', t.2), e', K', g, hx, hK, he, hg, isCoCartesianEdge_pairEdge
    (isCoCartesianEdge_readMap_left hS hm e hec t.2 K)
    (isCoCartesianEdge_readMap_right hS hm (x', t.2) g hgc)⟩

omit hm in
/-- The two readings of a family of functors of two variables in sets are naturally equivalent. -/
theorem areNaturallyEquivalentOver_readMap : AreNaturallyEquivalentOver TypeProd.proj
    (readMap S (intervalModules ▷ (cubeFamilies.{1} 0 : SSet.{1})))
    (readMap S (cubesProduct (Nat.add_comm 1 0) ≫ intervalsAtPoint)) := by
  refine areNaturallyEquivalentOver_of_eq_at_point (readMap_comp_proj hS isReading_intervals)
    (readMap_comp_proj hS isReading_products)
    (isCoCartesianEdge_readMap_right hS isReading_intervals)
    (isCoCartesianEdge_readMap_right hS isReading_products)
    (detects_readMap hS isReading_intervals) (detects_readMap hS isReading_products) ?_ fun t => ?_
  · have key : ∀ m : (cubeFamilies.{1} 1 : SSet.{1}) ⊗ (cubeFamilies.{1} 0 : SSet.{1}) ⟶
        nerve ModuleFamily.{1} ⊗ (cubeFamilies.{1} 0 : SSet.{1}),
        atPoint _ ≫ readMap S m = lift (fst _ C ≫ lift (𝟙 _)
          (SSet.const (cubesVertex fun _ : Fin 1 => 1)) ≫ m) (snd _ C) ≫
            MonoidalClosed.uncurry S := fun m => rfl
    rw [key, key, readings_eq_at_point]
  · obtain ⟨x₀, e, hx₀⟩ := exists_edge_from_empty t.1
    exact ⟨(x₀, t.2), Edge.mk (e.edge, C.σ 0 t.2) (Prod.ext e.src_eq (Edge.id t.2).src_eq)
      (Prod.ext e.tgt_eq (Edge.id t.2).tgt_eq), hx₀⟩

end FurtherTheory.SetCentres

end
