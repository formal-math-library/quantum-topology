/-
The values of the runs and the complex of the edges between them.
-/
import Canon.Lemmas.FloerLinks.Homology.SplitTowerPure
import Canon.Lemmas.StatementNotions.KernelCalculus.KernelModels.RunTowers

/-!
# The values of the runs

The value of a word at the point is the total cohomology of the object of its run, its degree
pieces being pieces of one bidegree each.  If these span, a tower over runs makes the complex of
the maps induced by its edges, degree by degree, compute the cohomology of the filtered complex.
This is `Cube/RunValues` over the towers of `KernelModels/RunTowers`.

## Main definitions

* `KernelCalculus.KhovanovStudies.KernelModels.edgeValue`

## Main results

* `KernelCalculus.KhovanovStudies.KernelModels.exists_edgeComplex`
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram Diagram

open CautisKamnitzer KernelCalculus.CautisKamnitzer

namespace KernelCalculus.KhovanovStudies.KernelModels

open KernelCalculus

open StateLayers FlatResolution

section Run

universe w' v v' u

variable {L : Type*} {K : Type w'} [CommRing K] {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  {next : L → ℕ → ℕ} (F : StepFunctors.{w', v, v'} K C next) {I : Type*}
  (part : ∀ n, I → ∀ X : C n, Submodule K ((F.value n).obj X))

/-- The value of a word with its parts is that of its run. -/
theorem alongPart_run : ∀ (W : List L) (n m : ℕ) (hW : lastRow next W n = m) (X : C n),
    (⟨(F.along W n).obj X, fun i => F.alongPart part W n i X⟩ :
        Σ' M : ModuleCat.{v'} K, I → Submodule K M) =
      ⟨(F.value m).obj (run F W n m hW X), fun i => part m i (run F W n m hW X)⟩
  | [], n, m, hW, _ => by
    obtain rfl : n = m := hW
    rfl
  | s :: W, n, m, hW, X => alongPart_run W _ m hW ((F.step s n).obj X)

omit [CommRing K] in
/-- Modules with parts that are equal have the same members in the parts. -/
theorem mem_part_congr {K : Type w'} [CommRing K]
    {s t : Σ' M : ModuleCat.{v'} K, I → Submodule K M} (h : s = t) (e : s.1 = t.1) (i : I)
    (v : s.1) : (eqToHom e).hom v ∈ t.2 i ↔ v ∈ s.2 i := by
  subst h
  rfl

/-- A map between modules renamed on both sides. -/
theorem eqToHom_map_eqToHom {A A' B B' : ModuleCat.{v'} K} (ea : A = A') (eb : B = B')
    (g : A' ⟶ B') (u : A') :
    (eqToHom ea ≫ g ≫ eqToHom eb.symm).hom ((eqToHom ea.symm).hom u) =
      (eqToHom eb.symm).hom (g.hom u) := by
  subst ea eb
  rfl

end Run

/-- A zero component induces zero. -/
theorem componentMap_eq_zero.{w₁, v₁, u₁, v₂, u₂} {C : Type u₁} [Category.{v₁} C] [Abelian C]
    [HasDerivedCategory.{w₁} C] {ι : Type} [Fintype ι] {ht : ι → ℤ} {B : CochainComplex C ℤ}
    (T : FloerLinks.SplitTower ι ht B) {K : Type u₂} [CommRing K] (E : C ⥤ ModuleCat.{v₂} K)
    [E.Additive] {x y : ι} (h : T.component x y = 0) (m m' : ℤ) (hm : m + 1 = m') :
    T.componentMap E x y m m' hm = 0 := by
  simp only [FloerLinks.SplitTower.componentMap, h, Functor.shiftMap, Functor.map_zero,
    Limits.zero_comp]
  exact E.map_zero _ _

variable {w : Fin 2 → ℤ} {N : ℕ} (hN : 0 < N)

/-- The value of a word at the point. -/
@[reducible] def wordValue (W : List LayerStep) : ModuleCat.{0} ℂ :=
  ((layerFunctors w hN).along W 0).obj (pointRow w N)

/-- The degree part of the value of a word at the point. -/
@[reducible] def wordPart (W : List LayerStep) (q : ℤ) : Submodule ℂ (wordValue (w := w) hN W) :=
  StepFunctors.alongPart (layerFunctors w hN) (rowPart w hN) W 0 q (pointRow w N)

section Word

variable {W W' : List LayerStep} (hW : lastRow afterLayer W 0 = 0)
  (hW' : lastRow afterLayer W' 0 = 0)

/-- The value of a word is the total cohomology of its run. -/
theorem wordValue_eq :
    wordValue (w := w) hN W = (totalValue w N).obj (pointRun hN W 0 hW ⟨hN⟩) :=
  congrArg PSigma.fst (alongPart_run (layerFunctors w hN) (rowPart w hN) W 0 0 hW (pointRow w N))

/-- The map of values of a map between runs. -/
def edgeValue (f : pointRun (w := w) hN W 0 hW ⟶ pointRun hN W' 0 hW') :
    wordValue (w := w) hN W →ₗ[ℂ] wordValue (w := w) hN W' :=
  (eqToHom (wordValue_eq hN hW) ≫ (totalValue w N).map (f ⟨hN⟩) ≫
    eqToHom (wordValue_eq hN hW').symm).hom

/-- An edge induces the lifted map of a crossing. -/
theorem exists_liftMap_eq_edgeValue {δ : ResolutionMaps w N}
    {f : pointRun (w := w) hN W 0 hW ⟶ pointRun hN W' 0 hW'} (hf : IsRunEdge hN δ f) :
    ∃ (A B : List LayerStep) (k i : ℕ) (b : Bool)
      (hs : W = A ++ .inr ((b, false), i) :: B) (hs' : W' = A ++ .inr ((!b, true), i) :: B)
      (hA : lastRow afterLayer A 0 = k),
      StepFunctors.liftMap (layerEdge δ hN B k i b) A hs hs' hA (pointRow w N) =
        edgeValue hN hW hW' f :=
  hf [] W W' (List.append_nil W).symm (List.append_nil W').symm

/-- The weight part of a bidegree as a functor of modules. -/
@[reducible] def weightValue (w : Fin 2 → ℤ) (N : ℕ) (q : ℤ) :
    (chartDiagram (Nat.zero_le N) 2 w).Modules ⥤ ModuleCat.{0} ℂ :=
  ObjectProperty.ι _ ⋙
    (evaluation (chartDiagram (Nat.zero_le N) 2 w).Site _).obj
      ⟨⟨Finset.univ, Finset.univ_nonempty⟩, -q⟩

/-- A degree piece of a run into the value of its word. -/
def runInclusion (q : ℤ) :
    (pointPiece w N (0 - q) (-q)).obj (pointRun hN W 0 hW ⟨hN⟩) →ₗ[ℂ] wordValue (w := w) hN W :=
  (eqToHom (wordValue_eq hN hW).symm).hom ∘ₗ totalInclusion w N _ (0 - q, -q)

/-- It is injective. -/
theorem injective_runInclusion (q : ℤ) :
    Function.Injective (runInclusion (w := w) hN hW q) :=
  ((eqToIso (wordValue_eq hN hW).symm).toLinearEquiv.injective.comp (DirectSum.of_injective _))

/-- Its range is the degree part. -/
theorem range_runInclusion (q : ℤ) :
    LinearMap.range (runInclusion (w := w) hN hW q) = wordPart hN W q := by
  ext v
  refine Iff.trans ?_ (mem_part_congr
    (alongPart_run (layerFunctors w hN) (rowPart w hN) W 0 0 hW (pointRow w N))
    (wordValue_eq hN hW) q v)
  show v ∈ LinearMap.range _ ↔ _ ∈ LinearMap.range (totalInclusion w N _ (0 - q, -q))
  let e := (eqToIso (wordValue_eq (w := w) hN hW)).toLinearEquiv
  exact ⟨fun ⟨u, hu⟩ => ⟨u, (hu ▸ (e.apply_symm_apply _).symm :)⟩,
    fun ⟨u, hu⟩ => ⟨u, (congrArg e.symm hu).trans (e.symm_apply_apply v)⟩⟩

/-- Off the diagonal of bidegrees a run has nothing if the degree parts span. -/
theorem isZero_pointPiece_run (hspan : iSup (wordPart (w := w) hN W) = ⊤) {i j : ℤ} (hij : i ≠ j) :
    IsZero ((pointPiece w N i j).obj (pointRun hN W 0 hW ⟨hN⟩)) := by
  let Y := pointRun (w := w) hN W 0 hW ⟨hN⟩
  have hY : iSup (degreePart w 0 Y) = ⊤ :=
    (congrArg (fun s : Σ' M : ModuleCat.{0} ℂ, ℤ → Submodule ℂ M => iSup s.2 = ⊤)
      (alongPart_run (layerFunctors w hN) (rowPart w hN) W 0 0 hW (pointRow w N))).mp hspan
  have hker : iSup (degreePart w 0 Y) ≤ LinearMap.ker (totalProjection w Y (i, j)) := by
    refine iSup_le fun q => ?_
    rintro _ ⟨u, rfl⟩
    exact LinearMap.mem_ker.2 (DFinsupp.single_eq_of_ne (β := pieceSpace w N Y)
      fun h => hij (by simpa using (congrArg Prod.fst h).trans (by simpa using
        (congrArg Prod.snd h).symm)))
  refine @ModuleCat.isZero_of_subsingleton _ _ _ (subsingleton_of_forall_eq 0 fun u => ?_)
  exact (DirectSum.component.lof_self (M := pieceSpace w N Y) ℂ (i, j) u).symm.trans
    (hker (hY ▸ Submodule.mem_top))

/-- The sum of the pieces carries a piece by its own map. -/
theorem totalValue_map_totalInclusion
    {X Y : DerivedCategory (chartDiagram (Nat.zero_le N) 2 w).Modules} (g : X ⟶ Y) (p : ℤ × ℤ)
    (u : (pointPiece w N p.1 p.2).obj X) :
    ((totalValue w N).map g).hom (totalInclusion w N X p u) =
      totalInclusion w N Y p (((pointPiece w N p.1 p.2).map g).hom u) :=
  DirectSum.lmap_lof (M := pieceSpace w N X) (N := pieceSpace w N Y)
    (fun p => ((pointPiece w N p.1 p.2).map g).hom) p u

/-- The map of an edge on a degree piece. -/
theorem edgeValue_runInclusion (f : pointRun (w := w) hN W 0 hW ⟶ pointRun hN W' 0 hW') (q : ℤ)
    (u : (pointPiece w N (0 - q) (-q)).obj (pointRun hN W 0 hW ⟨hN⟩)) :
    edgeValue hN hW hW' f (runInclusion hN hW q u) =
      runInclusion hN hW' q (((pointPiece w N (0 - q) (-q)).map (f ⟨hN⟩)).hom u) := by
  refine (eqToHom_map_eqToHom (wordValue_eq hN hW) (wordValue_eq hN hW')
    ((totalValue w N).map (f ⟨hN⟩)) (totalInclusion w N _ (0 - q, -q) u)).trans ?_
  exact congrArg (eqToHom (wordValue_eq hN hW').symm).hom
    (totalValue_map_totalInclusion (f ⟨hN⟩) (0 - q, -q) u)

end Word

variable {δ : ResolutionMaps w N} {n : ℕ} {word : (Fin n → Bool) → List LayerStep}
  {B : CochainComplex (chartDiagram (Nat.zero_le N) 2 w).Modules ℤ}
  (T : WordTower hN δ hN height word Adjacent B)

/-- The value of a piece in its degree is the degree part of the word. -/
def pieceEquiv (q : ℤ) (x : Fin n → Bool) :
    (weightValue w N q).obj ((DerivedCategory.homologyFunctor _ (height x + (0 - q))).obj
      (DerivedCategory.Q.obj (T.tower.piece x))) ≃ₗ[ℂ] wordPart (w := w) hN (word x) q :=
  ((weightValue w N q).mapIso
      ((DerivedCategory.homologyFunctor _ (height x + (0 - q))).mapIso (T.pieceIso x) ≪≫
        ((DerivedCategory.homologyFunctor _ 0).shiftIso (-height x) (height x + (0 - q)) (0 - q)
          (by omega)).app _)).toLinearEquiv ≪≫ₗ
    LinearEquiv.ofInjective (runInclusion hN (T.last x) q) (injective_runInclusion hN _ q) ≪≫ₗ
      LinearEquiv.ofEq _ _ (range_runInclusion hN _ q)

open scoped Classical in
/-- **The complex of the edges of a tower over runs computes the cohomology of the filtered
complex, degree by degree.** -/
theorem exists_edgeComplex (hspan : ∀ x, iSup (wordPart (w := w) hN (word x)) = ⊤) :
    ∃ d : ∀ x y, wordValue (w := w) hN (word x) →ₗ[ℂ] wordValue (w := w) hN (word y),
      (∀ x y, d x y ≠ 0 → Adjacent x y) ∧
      (∀ x y, Adjacent x y → ∃ (r : ℂˣ)
        (f : pointRun (w := w) hN (word x) 0 (T.last x) ⟶ pointRun hN (word y) 0 (T.last y)),
        IsRunEdge hN δ f ∧ d x y = (r : ℂ) • edgeValue hN (T.last x) (T.last y) f) ∧
      (∀ x z, ∑ y, d y z ∘ₗ d x y = 0) ∧
      ∀ q : ℤ, ∃ (Cx : CochainComplex (ModuleCat.{0} ℂ) ℕ) (iso : ∀ i : ℕ, Cx.X i ≃ₗ[ℂ]
        ↥(Submodule.pi Set.univ fun x => if height x = (i : ℤ) then wordPart hN (word x) q else ⊥ :
          Submodule ℂ (∀ x, wordValue (w := w) hN (word x)))),
        (∀ (i : ℕ) (v : Cx.X i) y,
          (iso (i + 1) ((Cx.d i (i + 1)).hom v) : ∀ x, wordValue (w := w) hN (word x)) y =
            ∑ x, d x y ((iso i v : ∀ x, wordValue (w := w) hN (word x)) x)) ∧
        ∀ (a : ℕ) (m : ℤ), m = a + (0 - q) →
          Nonempty ((pointPiece w N m (-q)).obj (DerivedCategory.Q.obj B) ≃ₗ[ℂ]
            Cx.homology a) := by
  choose r f hf hc using fun x y (h : Adjacent x y) =>
    T.edge x y h (by have := h.height_eq; omega)
  let d : ∀ x y, wordValue (w := w) hN (word x) →ₗ[ℂ] wordValue (w := w) hN (word y) := fun x y =>
    if h : Adjacent x y then
      (((r x y h : ℤˣ) : ℤ) : ℂ) • edgeValue hN (T.last x) (T.last y) (f x y h)
    else 0
  have hsupp : ∀ x y, height y ≠ height x + 1 → d x y = 0 := fun x y h =>
    dif_neg fun h' => h h'.height_eq
  have hd : ∀ q x y (h : height x + 1 = height y)
      (v : (weightValue w N q).obj ((DerivedCategory.homologyFunctor _ (height x + (0 - q))).obj
        (DerivedCategory.Q.obj (T.tower.piece x)))),
      d x y (pieceEquiv hN T q x v) = (pieceEquiv hN T q y
        ((T.tower.componentMap (weightValue w N q) x y (height x + (0 - q)) (height y + (0 - q))
          (by omega)).hom v) : wordValue (w := w) hN (word y)) := fun q x y h v => by
    by_cases hxy : Adjacent x y
    · have key := T.tower.componentMap_eq_of_shiftEdge (weightValue w N q) (T.pieceIso x)
        (T.pieceIso y) _ _ (hc x y hxy) (height x + (0 - q)) (height y + (0 - q)) (0 - q)
        (by omega) (by omega)
      simp only [d, dif_pos hxy, LinearMap.smul_apply]
      refine (congrArg ((((r x y hxy : ℤˣ) : ℤ) : ℂ) • ·)
        (edgeValue_runInclusion hN (T.last x) (T.last y) (f x y hxy) q _)).trans ?_
      rw [Int.cast_smul_eq_zsmul]
      refine (map_zsmul (runInclusion hN (T.last y) q) _ _).symm.trans ?_
      refine congrArg (runInclusion hN (T.last y) q) ?_
      exact (ConcreteCategory.congr_hom key v).symm
    · have h0 : T.tower.component x y = 0 := by_contra fun h' => hxy (T.support x y h')
      have hm := componentMap_eq_zero T.tower (weightValue w N q) h0 (height x + (0 - q))
        (height y + (0 - q)) (by omega)
      simp [d, dif_neg hxy, hm]
  refine ⟨d, fun x y hxy => by_contra fun h => hxy (dif_neg h), fun x y hxy =>
    ⟨Units.map (Int.castRingHom ℂ).toMonoidHom (r x y hxy), f x y hxy, hf x y hxy, dif_pos hxy⟩,
    fun x z => LinearMap.ext fun v => ?_, fun q => ?_⟩
  · have hv : v ∈ iSup (wordPart (w := w) hN (word x)) := hspan x ▸ Submodule.mem_top
    induction hv using Submodule.iSup_induction' with
    | mem q v hv =>
      simpa using T.tower.sum_apply_apply_eq_zero (weightValue w N q) (0 - q)
        (fun x => wordPart hN (word x) q) (pieceEquiv hN T q) d hsupp (hd q) x z hv
    | zero => simp
    | add v u _ _ h h' => simp only [map_add, h, h']
  · exact T.tower.exists_componentComplex (weightValue w N q) (0 - q)
      (fun x => wordPart hN (word x) q) (pieceEquiv hN T q) d hsupp
      (fun x m hm => (isZero_pointPiece_run hN (T.last x) (hspan x)
        (show -height x + m ≠ -q by omega)).of_iso ((weightValue w N q).mapIso
          ((DerivedCategory.homologyFunctor _ m).mapIso (T.pieceIso x) ≪≫
            ((DerivedCategory.homologyFunctor _ 0).shiftIso (-height x) m (-height x + m) rfl).app
              _)))
      (hd q)

end KernelCalculus.KhovanovStudies.KernelModels

end
