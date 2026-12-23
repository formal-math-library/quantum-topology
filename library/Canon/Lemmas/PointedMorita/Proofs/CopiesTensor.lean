import Canon.Lemmas.PointedMorita.Proofs.DisjointCopies

/-!
# Prefactorization algebras on a disjoint union from algebras on the parts

Let the space `X` be the disjoint union of finitely many copies of `Z`.  Algebras on the open
subsets of the copies that turn disjoint unions into tensor products come from one on `X`: its value
on an open subset is the tensor product of the values on the parts.

## Main results

* `FactorizationHomology.IsCopies.exists_of_images`: algebras on the copies come from an algebra on
  their union.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  TopologicalSpace InfinityCat

noncomputable section

namespace FactorizationHomology

variable {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z] {r : ℕ} {K V : SSet.{u}}
  {q : V ⟶ nerve FinPtd.{u}}

namespace IsCopies

variable {e : Fin r → Z → X} {c : Fin r → Opens Z →o Opens X} {s : Fin r → Opens X →o Opens Z}
  (h : IsCopies e c s) {B : Fin r → (nerve (OpenFam Z) ⊗ K ⟶ V)}

/-- The tensor product of the values on the parts is an algebra. -/
theorem exists_ofTraces [hq : IsSymmetricMonoidal q] (hB : ∀ i, KeepsUnions q (B i)) :
    ∃ (a A : nerve (OpenFam X) ⊗ K ⟶ V), KeepsUnions q A ∧
      a ≫ q = fst (nerve (OpenFam X)) K ≫ nerveMap (split h ⋙ OpenFam.index X) ∧
      (∀ i, IsNaturalTransport q (fst (nerve (OpenFam X)) K)
        (Functor.whiskerRight (toPart h i) (OpenFam.index X)) a (nerveMap (traces h i) ▷ K ≫ B i)) ∧
      IsNaturalTransport q (fst (nerve (OpenFam X)) K)
        (Functor.whiskerRight (toWhole h) (OpenFam.index X)) a A := by
  have hq' : IsCoCartesianFibration q := hq.isCoCartesianFibration
  obtain ⟨a, ha, haB⟩ := h.isPartition_toPart.exists_transports (q := q)
    (K := nerve (OpenFam X) ⊗ K) (g := fst _ K) (b := fun i => nerveMap (traces h i) ▷ K ≫ B i)
    fun i => by
      rw [Category.assoc, (hB i).comp_eq, whiskerRight_fst_assoc]
      rfl
  obtain ⟨A, hA⟩ := exists_isNaturalTransport hq'
    (Functor.whiskerRight (toWhole h) (OpenFam.index X)) ha
  refine ⟨a, A, ⟨hA.finish_comp, fun {U W} f hf k => hA.isCoCartesianEdge_app hq'
    (h.isPartition_toPart.isCoCartesianEdge_app haB ha fun i => ?_)⟩, ha, haB, hA⟩
  refine cast (congrArg (fun e => IsCoCartesianEdge q ((B i).app (op ⦋1⦌) (e, K.σ 0 k)))
    (nerveMap_app_mk₁ (traces h i) f).symm) ((hB i).isCoCartesianEdge ((traces h i).map f)
      (fun b x hx => ?_) k)
  obtain ⟨a, ha, hxa⟩ := hf b _ (h.mem_trace.1 hx)
  exact ⟨a, ha, h.mem_trace.2 hxa⟩

/-- The inclusion of the copy `j` in all copies of a family. -/
def toCopy (j : Fin r) :
    OpenFam.index Z ⟶ images h j ⋙ split h ⋙ OpenFam.index X where
  app U := fun (p : Fin U.card) => some (finProdFinEquiv (j, p))
  naturality U W f := by
    funext (p : Fin U.card)
    change (f.1 p).bind (fun p' => some (finProdFinEquiv (j, p'))) =
      (some (finProdFinEquiv.symm (finProdFinEquiv (j, p))).1).bind fun x =>
        (f.1 (finProdFinEquiv.symm (finProdFinEquiv (j, p))).2).map fun y => finProdFinEquiv (x, y)
    rw [Equiv.symm_apply_apply, Option.bind_some]
    exact Option.map_eq_bind.symm

/-- The functor to the empty family. -/
abbrev emptyFam : OpenFam Z ⥤ OpenFam Z := (Functor.const _).obj ⟨0, Fin.elim0⟩

/-- The images in the copy `j` have empty traces in another copy `i`. -/
def ofEmpty (i j : Fin r) : emptyFam ⟶ images h j ⋙ traces h i where
  app _ := ⟨fun (a : Fin 0) => a.elim0, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
  naturality _ _ _ := Subtype.ext (funext fun a => Fin.elim0 a)

/-- The copy `j` of a family has itself as its trace in this copy. -/
theorem nerveMap_images_traces (j : Fin r) :
    nerveMap (images h j) ≫ nerveMap (traces h j) = 𝟙 (nerve (OpenFam Z)) := by
  have : ∀ (P : Opens Z →o Opens Z) (hP), P = OrderHom.id →
      nerveMap (OpenFam.mapOpens P hP) = 𝟙 (nerve (OpenFam Z)) := by
    rintro _ _ rfl
    rfl
  exact this ((s j).comp (c j)) (fun U V hUV => h.disjoint_trace j _ _ (h.disjoint_image j U V hUV))
    (h.trace_image j)

/-- The part in the copy `i` of the copy `i` of a family. -/
theorem toCopy_toPart (i : Fin r) : h.toCopy i ≫ (images h i).whiskerLeft
    (Functor.whiskerRight (toPart h i) (OpenFam.index X)) = 𝟙 (OpenFam.index Z) := by
  ext U
  funext (p : Fin U.card)
  have e := finProdFinEquiv.symm_apply_apply (i, p)
  exact (if_pos (congrArg Prod.fst e)).trans (congrArg (fun x : Fin r × Fin U.card => some x.2) e)

theorem toCopy_toWhole (j : Fin r) : h.toCopy j ≫ (images h j).whiskerLeft
    (Functor.whiskerRight (toWhole h) (OpenFam.index X)) = 𝟙 (OpenFam.index Z) := by
  ext U
  funext (p : Fin U.card)
  exact congrArg (fun x : Fin r × Fin U.card => some x.2) (finProdFinEquiv.symm_apply_apply (j, p))

/-- **Prefactorization algebras on the copies come from one on their union.** -/
theorem exists_of_images [hq : IsSymmetricMonoidal q] (hB : ∀ i, KeepsUnions q (B i)) :
    ∃ A : nerve (OpenFam X) ⊗ K ⟶ V, KeepsUnions q A ∧
      ∀ j, AreNaturallyEquivalentOver q (nerveMap (images h j) ▷ K ≫ A) (B j) := by
  have hq' : IsCoCartesianFibration q := hq.isCoCartesianFibration
  obtain ⟨a, A, hA, ha, haB, haA⟩ := h.exists_ofTraces hB
  refine ⟨A, hA, fun j => ?_⟩
  have hBj : B j ≫ q = fst (nerve (OpenFam Z)) K ≫ nerveMap (OpenFam.index Z) := (hB j).comp_eq
  obtain ⟨b, hb⟩ := exists_isNaturalTransport hq' (h.toCopy j) hBj
  have key : AreNaturallyEquivalentOver q (nerveMap (images h j) ▷ K ≫ a) b := by
    choose b' hb' using fun i => exists_isNaturalTransport hq' ((images h j).whiskerLeft
      (Functor.whiskerRight (toPart h i) (OpenFam.index X))) hb.finish_comp
    refine (h.isPartition_toPart.whiskerLeft (images h j)).equivalent_of_transports
      (fun i => (haB i).restrict (images h j)) (haA.restrict (images h j)).start_comp hb'
      hb.finish_comp fun i => ?_
    have hi := hb.trans hq' (hb' i)
    by_cases hij : i = j
    · subst hij
      rw [← comp_whiskerRight_assoc, h.nerveMap_images_traces, id_whiskerRight, Category.id_comp]
      exact IsNaturalTransport.equivalent_of_id (F := OpenFam.index Z) hq' (h.toCopy_toPart i ▸ hi)
    · -- the trace in another copy is the unit
      let ζ : OpenFam.index Z ⟶ emptyFam ⋙ OpenFam.index Z :=
        { app := fun U (_ : Fin U.card) => none
          naturality := fun _ _ f => funext fun p => Option.bind_fun_none (f.1 p) }
      obtain ⟨z, hz⟩ := exists_isNaturalTransport hq' ζ hBj
      have hT := isNaturalTransport_of_isCoCartesianEdge (hB i).comp_eq (h.ofEmpty i j) fun U k =>
        (hB i).isCoCartesianEdge ((h.ofEmpty i j).app U) (fun b x hx => by
          have : x ∈ s i (c j (U.mem b)) := hx
          rw [h.trace_image_of_ne hij] at this
          exact this.elim) k
      have hu := hz.trans hq' (hT.equivalent_trans hq' (areNaturallyEquivalentOver_of_card_eq_zero
        (fun _ => rfl) hz.finish_comp hT.start_comp))
      have e : h.toCopy j ≫ (images h j).whiskerLeft (Functor.whiskerRight (toPart h i)
          (OpenFam.index X)) = ζ ≫ Functor.whiskerRight (h.ofEmpty i j) (OpenFam.index Z) := by
        ext U
        funext (p : Fin U.card)
        exact if_neg fun h' => hij (h'.symm.trans
          (congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (j, p))))
      rw [← comp_whiskerRight_assoc]
      have := hq'.1
      exact hu.equivalent hq' (e ▸ hi) (CatTransfer.areNaturallyEquivalentOver_rfl _)
  have h₁ := (haA.restrict (images h j)).equivalent_trans hq'
    (CatTransfer.areNaturallyEquivalentOver_symm hq' key)
  have h₂ := hb.trans hq' h₁
  exact CatTransfer.areNaturallyEquivalentOver_symm hq' (IsNaturalTransport.equivalent_of_id
    (F := OpenFam.index Z) hq' (h.toCopy_toWhole j ▸ h₂))

end IsCopies

end FactorizationHomology
