import Canon.Models.DiagramSpectra.Homotopy
import Canon.Models.DiagramSpectra.LoopPostcomp
import Canon.Models.DiagramSpectra.Sequence
import Canon.Topology.Category.CompactlyGenerated.Diagonal

/-!
# The loops of the shift

For a spectrum `X` over `N` the spectrum `RX` has `n`-th space `ΩXₙ₊₁`; the adjoint structure
maps form a natural map `X → RX`, a level equivalence on Ω-spectra, and `R` keeps level
equivalences.  Hence there is one class of maps from `X` to an Ω-spectrum when `Xₙ₊₁` is a point
for every `n`.
-/

open CategoryTheory MonoidalCategory Limits KTop KTopStar Topology OnePoint DiagramSpectra

noncomputable section

namespace DiagramSpectraModels

attribute [local instance] homTopology

/-- An endomorphism in `N` acts as the identity. -/
theorem pointMap_map_self (X : Discrete ℕ ⥤ TObj.{0}) {a : ℕ}
    (f : (⟨a⟩ : Discrete ℕ) ⟶ ⟨a⟩) (x : (X.obj ⟨a⟩).obj.right) : pointMap (X.map f) x = x := by
  rw [Subsingleton.elim f (𝟙 _), X.map_id]
  rfl

variable (X : Spectra sphereMonoid)

/-- Acting by the zero sphere is the identity. -/
theorem σ_zero (d : ℕ) (x : (X.space.obj ⟨d⟩).obj.right) :
    ap (X.σ ⟨d⟩ ⟨0⟩).right (smk x (toK ((Fin.elim0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)))) = x := by
  refine Eq.trans ?_ (X.σ_one ⟨d⟩ x)
  exact (pointMap_map_self X.space (a := d) _ _).symm

/-- Acting by a juxtaposition is acting twice. -/
theorem σ_appendPt (d e : ℕ) (x : (X.space.obj ⟨d⟩).obj.right) (a : OnePoint (Fin e → ℝ))
    (b : OnePoint (Fin 1 → ℝ)) :
    ap (X.σ ⟨d⟩ ⟨e + 1⟩).right (smk x (toK (appendPt (a, b)))) =
      ap (X.σ ⟨d + e⟩ ⟨1⟩).right (smk (ap (X.σ ⟨d⟩ ⟨e⟩).right (smk x (toK a))) (toK b)) := by
  refine (X.σ_assoc ⟨d⟩ ⟨e⟩ ⟨1⟩ x (toK a) (toK b)).symm.trans ?_
  exact pointMap_map_self X.space (a := d + e + 1) _ _

/-- The structure map is the action of the circle. -/
theorem structureMap_eq_σ (n : ℕ) (x : (X.space.obj ⟨n⟩).obj.right) (v : OnePoint (Fin 1 → ℝ)) :
    ap (structureMap (𝟭 _) theta X n).right (smk x (toK v)) =
      ap (X.σ ⟨n⟩ ⟨1⟩).right (smk x (toK v)) :=
  pointMap_map_self X.space (a := n + 1) _ _

/-- The adjoint structure map is the action of the circle. -/
theorem adjoint_eq_σ (n : ℕ) (x : (X.space.obj ⟨n⟩).obj.right) (v : OnePoint (Fin 1 → ℝ)) :
    (adjointStructureMap (𝟭 _) theta X n x).1 v = ap (X.σ ⟨n⟩ ⟨1⟩).right (smk x (toK v)) :=
  structureMap_eq_σ X n x v

variable {X}

/-- A map from a spectrum to the spectrum of a sequence is given by maps of the spaces commuting
with the structure maps. -/
def homToSeq (P : Seq) (f : ∀ n, X.space.obj ⟨n⟩ ⟶ P.X n)
    (hf : ∀ n x v, P.s n (pointMap (f n) x, v) =
      pointMap (f (n + 1)) ((adjointStructureMap (𝟭 _) theta X n x).1 v)) :
    X ⟶ P.spectrum where
  app :=
    { app := fun d => f d.as
      naturality := fun d d' g => by
        obtain ⟨d⟩ := d
        obtain ⟨d'⟩ := d'
        obtain rfl : d = d' := Discrete.eq_of_hom g
        rw [Subsingleton.elim g (𝟙 _), X.space.map_id, P.spectrum.space.map_id]
        exact (Category.id_comp _).trans (Category.comp_id _).symm }
  comm d e x a := by
    obtain ⟨d⟩ := d
    obtain ⟨e⟩ := e
    obtain ⟨p, rfl⟩ : ∃ p, toK p = a := ⟨fromK a, rfl⟩
    induction p using OnePoint.rec with
    | infty =>
      refine (ap_base (f (d + e)).hom).symm.trans ?_
      exact congrArg (pointMap (f (d + e)))
        ((congrArg (ap (X.σ ⟨d⟩ ⟨e⟩).right) (smk_base_right x)).trans (ap_base _)).symm
    | coe v =>
      change P.iter d e v (pointMap (f d) x) = pointMap (f (d + e)) _
      induction e with
      | zero =>
        rw [Subsingleton.elim v Fin.elim0, σ_zero]
        rfl
      | succ e ih =>
        change P.s (d + e) (P.iter d e (Fin.init v) (pointMap (f d) x), _) = _
        rw [ih, hf (d + e)]
        refine congrArg (pointMap (f (d + e + 1))) ?_
        rw [adjoint_eq_σ]
        refine Eq.trans (σ_appendPt X d e x _ _).symm ?_
        refine congrArg (fun u : Fin (e + 1) → ℝ =>
          ap (X.σ ⟨d⟩ ⟨e + 1⟩).right (smk x (toK (u : OnePoint (Fin (e + 1) → ℝ))))) ?_
        funext i
        induction i using Fin.lastCases with
        | last => exact Fin.append_right (Fin.init v) _ 0
        | cast i => exact Fin.append_left (Fin.init v) _ i

/-- A map of spectra commutes with the adjoint structure maps. -/
theorem adjoint_natural {Y : Spectra sphereMonoid} (f : X ⟶ Y) (n : ℕ)
    (x : (X.space.obj ⟨n⟩).obj.right) (v : OnePoint (Fin 1 → ℝ)) :
    (adjointStructureMap (𝟭 _) theta Y n (pointMap (f.app.app ⟨n⟩) x)).1 v =
      pointMap (f.app.app ⟨n + 1⟩) ((adjointStructureMap (𝟭 _) theta X n x).1 v) := by
  rw [adjoint_eq_σ, adjoint_eq_σ]
  exact f.comm ⟨n⟩ ⟨1⟩ x (toK v)

variable (X)

/-- The loops on the next space. -/
abbrev NextLoops (n : ℕ) : Type :=
  Loops (𝟭 (Discrete ℕ)) X (n + 1)

/-- The constant loop. -/
abbrev constLoop (n : ℕ) : NextLoops X n :=
  ⟨ContinuousMap.const _ (base (X.space.obj ⟨n + 1⟩).obj), rfl⟩

/-- The refinement of the loop space is weak Hausdorff. -/
theorem isWH_loops (n : ℕ) : IsWH (ofPt (kify (NextLoops X n)) (toK (constLoop X n))) := by
  have : WeakHausdorffSpace.{0} (level (𝟭 (Discrete ℕ)) X (n + 1)).obj.right :=
    (level (𝟭 (Discrete ℕ)) X (n + 1)).property
  refine wh_of_isClosed_diag _ ((WithGeneratedByTopology.isClosed_iff (X := KTest.{0})
    (Y := kify (NextLoops X n) × kify (NextLoops X n))).2 fun K g => ?_)
  have hc (i : kify (NextLoops X n) × kify (NextLoops X n) → kify (NextLoops X n))
      (hi : Continuous i) (t : OnePoint (Fin 1 → ℝ)) :
      Continuous fun k : K => (kifyCounit (NextLoops X n) (i (g k))).1 t :=
    ((ContinuousEvalConst.continuous_eval_const t).comp continuous_subtype_val).comp
      ((kifyCounit (NextLoops X n)).continuous.comp (hi.comp g.continuous))
  have he : {k : K | (g k).1 = (g k).2} = ⋂ t : OnePoint (Fin 1 → ℝ),
      {k : K | (kifyCounit (NextLoops X n) (g k).1).1 t =
        (kifyCounit (NextLoops X n) (g k).2).1 t} := by
    ext k
    simp only [Set.mem_iInter]
    constructor
    · intro h t
      exact congrArg (fun φ => (kifyCounit (NextLoops X n) φ).1 t) h
    · intro h
      exact (WithGeneratedByTopology.equiv (X := KTest.{0}) (Y := NextLoops X n)).injective
        (Subtype.ext (ContinuousMap.ext h))
  refine (congrArg IsClosed he).mpr (isClosed_iInter fun t => ?_)
  exact isClosed_eq_of_wh K ⟨_, hc Prod.fst continuous_fst t⟩ ⟨_, hc Prod.snd continuous_snd t⟩

/-- The loop space `ΩXₙ₊₁` as a based space. -/
abbrev loopsObj (n : ℕ) : TObj.{0} :=
  ⟨ofPt (kify (NextLoops X n)) (toK (constLoop X n)), isWH_loops X n⟩

/-- The adjoint structure map sends the base point to the constant loop. -/
theorem adjoint_base (n : ℕ) :
    adjointStructureMap (𝟭 _) theta X n (base (X.space.obj ⟨n⟩).obj) = constLoop X n :=
  Subtype.ext (ContinuousMap.ext fun v => (adjoint_eq_σ X n _ v).trans
    ((congrArg (ap (X.σ ⟨n⟩ ⟨1⟩).right) (smk_base_left _)).trans (ap_base _)))

/-- The component `Xₙ → ΩXₙ₊₁`. -/
def etaApp (n : ℕ) : X.space.obj ⟨n⟩ ⟶ loopsObj X n :=
  ObjectProperty.homMk (bmk (fun x => toK (adjointStructureMap (𝟭 _) theta X n x))
    (continuous_toK_comp (A := (X.space.obj ⟨n⟩).obj.right) _
      (adjointStructureMap (𝟭 _) theta X n).continuous)
    (congrArg toK (adjoint_base X n)))

/-- The sequence `n ↦ ΩXₙ₊₁`. -/
def loopsSeq : Seq where
  X := loopsObj X
  s n := ⟨fun p => pointMap (etaApp X (n + 1)) ((kifyCounit (NextLoops X n) p.1).1 p.2),
    (etaApp X (n + 1)).hom.right.hom.hom.continuous.comp
      ((continuous_subtype_val.comp
        ((kifyCounit (NextLoops X n)).continuous.comp continuous_fst)).eval continuous_snd)⟩
  s_base n _ := ap_base (etaApp X (n + 1)).hom
  s_infty n φ := (congrArg (pointMap (etaApp X (n + 1))) (kifyCounit (NextLoops X n) φ).2).trans
    (ap_base (etaApp X (n + 1)).hom)

variable {X} {Y Z : Spectra sphereMonoid}

/-- Postcomposition of loops with a map of spectra. -/
def loopsMap (f : X ⟶ Y) (n : ℕ) : loopsObj X n ⟶ loopsObj Y n :=
  ObjectProperty.homMk (bmk
    (fun φ => toK (loopsPostcomp (levelMap (𝟭 _) f (n + 1)) (ap_base (f.app.app ⟨n + 1⟩).hom)
      (kifyCounit (NextLoops X n) φ)))
    (continuous_toK_comp (A := kify (NextLoops X n)) _
      ((loopsPostcomp _ _).continuous.comp (kifyCounit (NextLoops X n)).continuous))
    (congrArg toK (Subtype.ext (ContinuousMap.ext fun _ => ap_base (f.app.app ⟨n + 1⟩).hom))))

/-- The endofunctor `X ↦ (n ↦ ΩXₙ₊₁)`. -/
def loopsShift : Spectra sphereMonoid ⥤ Spectra sphereMonoid where
  obj X := (loopsSeq X).spectrum
  map {X Y} f := homToSeq (loopsSeq Y) (loopsMap f) fun n φ v => by
    refine Eq.trans ?_ (congrArg (pointMap (loopsMap f (n + 1)))
      ((loopsSeq X).adjointStructureMap_apply n φ v).symm)
    refine congrArg (toK (T := NextLoops Y (n + 1))) (Subtype.ext (ContinuousMap.ext fun w => ?_))
    exact adjoint_natural f (n + 1) _ w
  map_id _ := Spectra.Hom.ext (NatTrans.ext (funext fun _ => ObjectProperty.hom_ext _
    (Under.UnderMorphism.ext (hom_ext' fun _ => rfl))))
  map_comp _ _ := Spectra.Hom.ext (NatTrans.ext (funext fun _ => ObjectProperty.hom_ext _
    (Under.UnderMorphism.ext (hom_ext' fun _ => rfl))))

/-- The natural map `X → ΩX₊₁`. -/
def eta : 𝟭 (Spectra sphereMonoid) ⟶ loopsShift where
  app X := homToSeq (loopsSeq X) (etaApp X) fun _ _ _ => rfl
  naturality _ _ f := Spectra.Hom.ext (NatTrans.ext (funext fun d => ObjectProperty.hom_ext _
    (Under.UnderMorphism.ext (hom_ext' fun x => congrArg toK
      (Subtype.ext (ContinuousMap.ext fun w => adjoint_natural f d.as x w))))))

/-- On an Ω-spectrum the natural map is a level equivalence. -/
theorem levelEquivalences_eta (hX : IsOmegaSpectrum (𝟭 _) theta X) :
    levelEquivalences (𝟭 _) (eta.app X) := fun n =>
  isWeakHomotopyEquiv_of_comp_left (g := kifyCounit (NextLoops X n)) isWeakHomotopyEquiv_kifyCounit
    (hX n)

/-- The endofunctor keeps level equivalences. -/
theorem levelEquivalences_loopsShift {f : X ⟶ Y} (hf : levelEquivalences (𝟭 _) f) :
    levelEquivalences (𝟭 _) (loopsShift.map f) := fun n =>
  isWeakHomotopyEquiv_of_comp_left (g := kifyCounit (NextLoops Y n)) isWeakHomotopyEquiv_kifyCounit
    (isWeakHomotopyEquiv_comp
      (isWeakHomotopyEquiv_loopsPostcomp (hf (n + 1)) (ap_base (f.app.app ⟨n + 1⟩).hom))
      (f := kifyCounit (NextLoops X n)) isWeakHomotopyEquiv_kifyCounit)

/-- There is one class of maps to an Ω-spectrum from a spectrum whose spaces of positive index
are points. -/
theorem subsingleton_levelHom_omega
    (hX : ∀ n : ℕ, Subsingleton (X.space.obj ⟨n + 1⟩).obj.right) {E : Spectra sphereMonoid}
    (hE : IsOmegaSpectrum (𝟭 _) theta E) :
    Subsingleton (levelHom (𝟭 (Discrete ℕ)) X E) := by
  let W := levelEquivalences (S := sphereMonoid) (𝟭 (Discrete ℕ))
  let L : W.Localization ⥤ W.Localization := Localization.Construction.lift (loopsShift ⋙ W.Q)
    fun _ _ f hf => W.Q_inverts _ (levelEquivalences_loopsShift hf)
  let τ : 𝟭 W.Localization ⟶ L :=
    Localization.Construction.natTransExtension (Functor.whiskerRight eta W.Q ≫
      eqToHom (Localization.Construction.fac _ _).symm)
  have hτ : IsIso (τ.app (W.Q.obj E)) := by
    rw [show τ.app (W.Q.obj E) = W.Q.map (eta.app E) ≫ 𝟙 _ from
      (congr_app (Localization.Construction.whiskerLeft_natTransExtension _) E).trans
        (by rw [NatTrans.comp_app, Functor.whiskerRight_app, eqToHom_app]; rfl)]
    have := W.Q_inverts _ (levelEquivalences_eta hE)
    exact inferInstanceAs (IsIso (W.Q.map (eta.app E) ≫ 𝟙 _))
  have hR : ∀ d : Discrete ℕ, Subsingleton ((loopsShift.obj X).space.obj d).obj.right := fun d =>
    ⟨fun φ ψ => (WithGeneratedByTopology.equiv (X := KTest.{0}) (Y := NextLoops X d.as)).injective
      (Subtype.ext (ContinuousMap.ext fun _ => (hX d.as).elim _ _))⟩
  have := subsingleton_levelHom_from (𝟭 (Discrete ℕ)) hR (loopsShift.obj E)
  refine ⟨fun u v => ?_⟩
  rw [← cancel_mono (τ.app (W.Q.obj E))]
  refine ((τ.naturality u).trans ?_).trans (τ.naturality v).symm
  exact congrArg (τ.app (W.Q.obj X) ≫ ·) (Subsingleton.elim (α := levelHom (𝟭 (Discrete ℕ))
    (loopsShift.obj X) (loopsShift.obj E)) _ _)

end DiagramSpectraModels
