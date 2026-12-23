import Canon.Lemmas.MainEquivalence.Commutators.Proofs.ColourCommutators

/-!
# Three colours of sheaves

Tuples of the colours of two or three sheaves, with labels.  A join of two colours can be one of the
colours of another tuple; its reading is the pullback of the exterior product.

## Main definitions and results

* `SatakeTheory.MainEquivalence.relabelTensor`: the pullback of an exterior product.
* `SatakeTheory.MainEquivalence.SheafPair.ofPart_join`: the reading of a join in another tuple.
* `SatakeTheory.MainEquivalence.SheafPair.comp_total_join`: maps to joins.
* `SatakeTheory.MainEquivalence.SheafTriple`: three colours of sheaves, with their exterior product
  `SatakeTheory.MainEquivalence.SheafTriple.op`.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement InfinityCat InfinityCat.Operators LanglandsSpectral.RankOne
  SatakeTheory.CoarseFunctor FactorisationOperad
open CategoryTheory.Functor (BaseChange)
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal
open LanglandsTheory.RanTuples (Labels wholeObj)
open SatakeTheory.CoarseFunctor.SheafReading (sheafRelabel)
open FactorisationColour (whole)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {r s t l n : ℕ}

/-- Three colours with common labels. -/
abbrev tripleLabels (ω₁ : Fin (r + 1) → Fin (n + 1)) (ω₂ : Fin (s + 1) → Fin (n + 1))
    (ω₃ : Fin (t + 1) → Fin (n + 1)) : CommonLabels.{u + 1} (Fin (n + 1)) where
  colours := tripleColours r s t
  cluster (a : Fin 3) := match a with
    | 0 => fun _ _ => trivial
    | 1 => fun _ _ => trivial
    | 2 => fun _ _ => trivial
  mark (a : Fin 3) := match a with
    | 0 => ω₁
    | 1 => ω₂
    | 2 => ω₃

section

variable {ω₁ : Fin (r + 1) → Fin (n + 1)} {ω₂ : Fin (s + 1) → Fin (n + 1)}
  {ω₃ : Fin (t + 1) → Fin (n + 1)} {χ : Fin (l + 1) → Fin (n + 1)} (o : Equiv.Perm (Fin 2))

/-- The first two of three colours joined, with their labels. -/
def tripleFirst {φ : Fin (r + 1) → Fin (l + 1)} {ψ : Fin (s + 1) → Fin (l + 1)}
    (h : AreJointlySurjective φ ψ) (h₁ : ∀ i, χ (φ i) = ω₁ i) (h₂ : ∀ i, χ (ψ i) = ω₂ i) :
    tripleLabels.{u} ω₁ ω₂ ω₃ ⟶ pairLabels χ ω₃ :=
  ⟨joinFirst h o, fun (a : Fin 3) (b : Fin 2) h i => match a, b, h with
    | 0, 0, _ => h₁ i
    | 1, 0, _ => h₂ i
    | 2, 1, _ => rfl⟩

/-- The outer two of three colours joined, with their labels. -/
def tripleOuter {φ : Fin (r + 1) → Fin (l + 1)} {ψ : Fin (t + 1) → Fin (l + 1)}
    (h : AreJointlySurjective φ ψ) (h₁ : ∀ i, χ (φ i) = ω₁ i) (h₃ : ∀ i, χ (ψ i) = ω₃ i) :
    tripleLabels.{u} ω₁ ω₂ ω₃ ⟶ pairLabels ω₂ χ :=
  ⟨joinOuter h o, fun (a : Fin 3) (b : Fin 2) h i => match a, b, h with
    | 0, 1, _ => h₁ i
    | 1, 0, _ => rfl
    | 2, 1, _ => h₃ i⟩

/-- The last two of three colours joined, with their labels. -/
def tripleLast {φ : Fin (s + 1) → Fin (l + 1)} {ψ : Fin (t + 1) → Fin (l + 1)}
    (h : AreJointlySurjective φ ψ) (h₂ : ∀ i, χ (φ i) = ω₂ i) (h₃ : ∀ i, χ (ψ i) = ω₃ i) :
    tripleLabels.{u} ω₁ ω₂ ω₃ ⟶ pairLabels ω₁ χ :=
  ⟨joinLast h o, fun (a : Fin 3) (b : Fin 2) h i => match a, b, h with
    | 0, 0, _ => rfl
    | 1, 1, _ => h₂ i
    | 2, 1, _ => h₃ i⟩

end

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {𝒴 : Type*} [Category* 𝒴] {P : 𝒴 ⥤ FactorisationOperad.{u + 1}} {𝒞 : ℕ → Type*}
  [∀ n, Category* (𝒞 n)] {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}} {R : SheafReading hm X W P O}
  {A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} r))}
  {V : ColoursQCoh hm (spreadPrestack X W (Labels.{u} s))}

section Couples

omit [CharZero k] [SSet.Quasicategory (DGAlgebra k)]

variable {Y : FactorisationOperad.{u + 1}} {c d : FactorisationColour.{u + 1}}
  (f : Y ⟶ couple c d) {t x₀ x₁ y : 𝒴} {π₀ : t ⟶ x₀} {π₁ : t ⟶ x₁}

private theorem eq_zero_or_eq_one (b : Fin 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

private theorem zero_ne_one_fin : (0 : Fin 2) ≠ 1 := by
  decide

/-- A map to an object over two colours is a pair of maps. -/
theorem exists_hom_couple (hP : HasTuples P)
    (h₀ : P.IsStronglyCocartesian (positionMap (couple c d) (0 : Fin 2)) π₀)
    (h₁ : P.IsStronglyCocartesian (positionMap (couple c d) (1 : Fin 2)) π₁)
    {a : y ⟶ x₀} {v : y ⟶ x₁}
    (ha : P.IsStronglyCocartesian (f ≫ positionMap (couple c d) (0 : Fin 2)) a)
    (hv : P.IsStronglyCocartesian (f ≫ positionMap (couple c d) (1 : Fin 2)) v) :
    ∃ q : y ⟶ t, P.IsStronglyCocartesian f q ∧ q ≫ π₀ = a ∧ q ≫ π₁ = v := by
  obtain ⟨q, ⟨hq, rfl, rfl⟩, -⟩ := hP.existsUnique_hom_pair f (b₀ := (0 : Fin 2))
    (b₁ := (1 : Fin 2)) eq_zero_or_eq_one π₀ π₁ h₀ h₁ a v ha.toIsHomLift hv.toIsHomLift
    zero_ne_one_fin
  exact ⟨q, hP.isStronglyCocartesian_of_parts f (b₀ := (0 : Fin 2)) (b₁ := (1 : Fin 2))
    eq_zero_or_eq_one zero_ne_one_fin _ _ h₀ h₁ q hq ha hv, rfl, rfl⟩

/-- Maps to an object over two colours are equal if their parts are. -/
theorem hom_ext_couple (hP : HasTuples P)
    (h₀ : P.IsStronglyCocartesian (positionMap (couple c d) (0 : Fin 2)) π₀)
    (h₁ : P.IsStronglyCocartesian (positionMap (couple c d) (1 : Fin 2)) π₁) {q q' : y ⟶ t}
    (hq : P.IsHomLift f q) (hq' : P.IsHomLift f q') (e₀ : q ≫ π₀ = q' ≫ π₀)
    (e₁ : q ≫ π₁ = q' ≫ π₁) : q = q' :=
  (hP.existsUnique_hom_pair f (b₀ := (0 : Fin 2)) (b₁ := (1 : Fin 2)) eq_zero_or_eq_one π₀ π₁ h₀ h₁
    _ _ (isHomLift_comp hq' h₀.toIsHomLift rfl) (isHomLift_comp hq' h₁.toIsHomLift rfl)
    zero_ne_one_fin).unique ⟨hq, e₀, e₁⟩ ⟨hq', rfl, rfl⟩

end Couples

section Pairs

variable {φ : Fin (r + 1) → Fin (l + 1)} {ψ : Fin (s + 1) → Fin (l + 1)}
  {χ : Fin (l + 1) → Fin (n + 1)} {ω₁ : Fin (r + 1) → Fin (n + 1)} {ω₂ : Fin (s + 1) → Fin (n + 1)}

omit [CharZero k] [SSet.Quasicategory (DGAlgebra k)] in
/-- Maps to the colours at other labels are given by their values. -/
theorem hom_relabel_ext (h : ∀ i, χ (φ i) = ω₁ i)
    {x : BaseChange (CommonLabels.forget (Fin (n + 1))) P}
    {B : BaseChange (CommonLabels.forget (Fin (r + 1))) P}
    {f : x ⟶ (relabelObjects χ).obj ((relabelObjects φ).obj B)} {g : x ⟶ (relabelObjects ω₁).obj B}
    (hb : f.base.1 = g.base.1) (ht : f.total = g.total) :
    f ≫ eqToHom (relabelObjects_comp h B) = g := by
  obtain rfl : χ ∘ φ = ω₁ := funext h
  exact (Category.comp_id _).trans (BaseChange.Hom.ext (Subtype.ext hb) ht)

/-- The pullback of an exterior product. -/
def relabelTensor (h₁ : ∀ i, χ (φ i) = ω₁ i) (h₂ : ∀ i, χ (ψ i) = ω₂ i)
    (V : ColoursQCoh hm (spreadPrestack X W (Labels.{u} s)))
    (A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} r))) :
    (sheafRelabel ω₂).obj V ⊗ (sheafRelabel ω₁).obj A ≅
      (sheafRelabel χ).obj ((sheafRelabel ψ).obj V ⊗ (sheafRelabel φ).obj A) :=
  tensorIso (SheafOp.relabelIso h₂ V) (SheafOp.relabelIso h₁ A) ≪≫
    Functor.Monoidal.μIso (sheafRelabel χ) _ _

namespace SheafPair

variable (E : SheafPair R A V) (h₁ : ∀ i, χ (φ i) = ω₁ i) (h₂ : ∀ i, χ (ψ i) = ω₂ i)
  {x : BaseChange (CommonLabels.forget (Fin (n + 1))) P}
  (q : x ⟶ (relabelObjects χ).obj (E.labelled φ ψ))

/-- The first sheaf after a map. -/
abbrev fstAt : SheafOp R x ((sheafRelabel ω₁).obj A) :=
  SheafOp.ofPart R ω₁ (q ≫ (relabelObjects χ).map (E.fstHom φ ψ) ≫
    eqToHom (relabelObjects_comp h₁ _))

/-- The second sheaf after a map. -/
abbrev sndAt : SheafOp R x ((sheafRelabel ω₂).obj V) :=
  SheafOp.ofPart R ω₂ (q ≫ (relabelObjects χ).map (E.sndHom φ ψ) ≫
    eqToHom (relabelObjects_comp h₂ _))

theorem relabel_fstOp : (SheafOp.relabel R χ (E.fstOp φ ψ)).comp ((R.read n).map q) =
    (E.fstAt h₁ q).map (SheafOp.relabelIso h₁ A).hom :=
  (congrArg (OpTo.comp _) (SheafOp.relabel_ofPart R h₁ _)).trans ((OpTo.comp_map _ _ _).symm.trans
    (congrArg (OpTo.map · _) (SheafOp.ofPart_comp R ω₁ q _).symm))

theorem relabel_sndOp : (SheafOp.relabel R χ (E.sndOp φ ψ)).comp ((R.read n).map q) =
    (E.sndAt h₂ q).map (SheafOp.relabelIso h₂ V).hom :=
  (congrArg (OpTo.comp _) (SheafOp.relabel_ofPart R h₂ _)).trans ((OpTo.comp_map _ _ _).symm.trans
    (congrArg (OpTo.map · _) (SheafOp.ofPart_comp R ω₂ q _).symm))

/-- The join of two colours, as one of the colours of another tuple. -/
theorem ofPart_join (h : AreJointlySurjective φ ψ) (o : Equiv.Perm (Fin 2))
    (H : Disjoint (E.sndAt h₂ q).positions (E.fstAt h₁ q).positions) :
    SheafOp.ofPart R χ (q ≫ (relabelObjects χ).map (E.join h o)) =
      ((E.sndAt h₂ q).tensor (E.fstAt h₁ q) H).map (relabelTensor h₁ h₂ V A).hom := by
  have e : SheafOp.ofPart R χ ((relabelObjects χ).map (E.join h o)) =
      ((SheafOp.relabel R χ (E.sndOp φ ψ)).tensor (SheafOp.relabel R χ (E.fstOp φ ψ))
        (SheafOp.disjoint_relabel R χ (E.disjoint φ ψ))).map (μ (sheafRelabel χ) _ _) :=
    (SheafOp.relabel_ofHom R χ _).symm.trans ((congrArg (SheafOp.relabel R χ)
      (E.ofHom_join h o)).trans (SheafOp.relabel_tensor R χ _))
  refine (SheafOp.ofPart_comp R χ q _).trans ((congrArg (OpTo.comp _) e).trans
    ((OpTo.comp_map _ _ _).symm.trans ?_))
  refine Eq.trans ?_ (OpTo.map_comp _ _ _).symm
  refine congrArg (OpTo.map · _) ((OpTo.comp_tensor _ _).trans ?_)
  exact (OpTo.tensor_congr (E.relabel_sndOp h₂ q) (E.relabel_fstOp h₁ q) _).trans
    (OpTo.tensor_map H _ _).symm

omit χ h₁ h₂ q in
/-- The reading of a map followed by a join. -/
theorem ofHom_comp_join (h : AreJointlySurjective φ ψ) (o : Equiv.Perm (Fin 2))
    {x : BaseChange (CommonLabels.forget (Fin (l + 1))) P} (p : x ⟶ E.labelled φ ψ)
    {a : SheafOp R x ((sheafRelabel φ).obj A)} {v : SheafOp R x ((sheafRelabel ψ).obj V)}
    (ha : SheafOp.ofPart R φ (p ≫ E.fstHom φ ψ) = a)
    (hv : SheafOp.ofPart R ψ (p ≫ E.sndHom φ ψ) = v)
    (H : Operators.Disjoint v.positions a.positions) :
    SheafOp.ofHom R (p ≫ E.join h o) = v.tensor a H :=
  (SheafOp.ofHom_comp R p _).trans ((congrArg (OpTo.comp _) (E.ofHom_join h o)).trans
    ((OpTo.comp_tensor _ _).trans (OpTo.tensor_congr ((SheafOp.ofPart_comp R ψ p _).symm.trans hv)
      ((SheafOp.ofPart_comp R φ p _).symm.trans ha) _)))

/-- Maps to joins are given by their bases and readings. -/
theorem comp_total_join (h : AreJointlySurjective φ ψ) (o : Equiv.Perm (Fin 2))
    {x : BaseChange (CommonLabels.forget (Fin (l + 1))) P} {p : x ⟶ E.labelled φ ψ}
    {N : ColoursQCoh hm (spreadPrestack X W (Labels.{u} l))} {c : x ⟶ (R.point l).obj N}
    (hb : c.base.1 = p.base.1 ≫ joinPair h o)
    {j : N ⟶ (sheafRelabel ψ).obj V ⊗ (sheafRelabel φ).obj A}
    (hj : SheafOp.ofHom R (p ≫ E.join h o) = (SheafOp.ofHom R c).map j) :
    p.total ≫ (E.join h o).total = c.total ≫ (R.colour l).map j := by
  refine congrArg BaseChange.Hom.total (SheafOp.hom_ext R (f := p ≫ E.join h o)
    (g := c ≫ (R.point l).map j) (Subtype.ext ?_) (hj.trans (SheafOp.ofHom_map R c j).symm))
  refine (congrArg (fun g => p.base.1 ≫ g.1) (E.base_join h o)).trans ?_
  exact hb.symm.trans (Category.comp_id _).symm

variable (R) in
/-- There are such tuples. -/
theorem nonempty (hP : HasTuples P) (A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} r)))
    (V : ColoursQCoh hm (spreadPrestack X W (Labels.{u} s))) : Nonempty (SheafPair R A V) := by
  obtain ⟨T, π, -, hπ⟩ := hP.exists_tuple (pairColours r s) (fun b : Fin 2 => match b with
    | 0 => (R.colour r).obj A
    | 1 => (R.colour s).obj V) fun b : Fin 2 => match b with
      | 0 => ((R.point r).obj A).obj_total
      | 1 => ((R.point s).obj V).obj_total
  exact ⟨⟨T, π (0 : Fin 2), π (1 : Fin 2), hπ (0 : Fin 2), hπ (1 : Fin 2)⟩⟩

variable {A' : ColoursQCoh hm (spreadPrestack X W (Labels.{u} r))}
  {V' : ColoursQCoh hm (spreadPrestack X W (Labels.{u} s))}

/-- **Maps of sheaves** give maps of tuples and of joins. -/
theorem exists_map (hP : HasTuples P) (E : SheafPair R A V) (E' : SheafPair R A' V') (a : A ⟶ A')
    (v : V ⟶ V') : ∃ u : E.tuple ⟶ E'.tuple, P.IsHomLift (𝟙 (pairColours r s)) u ∧
      u ≫ E'.fst = E.fst ≫ (R.colour r).map a ∧ u ≫ E'.snd = E.snd ≫ (R.colour s).map v ∧
        ∀ {n : ℕ} {φ : Fin (r + 1) → Fin (n + 1)} {ψ : Fin (s + 1) → Fin (n + 1)}
          (h : AreJointlySurjective φ ψ) (o : Equiv.Perm (Fin 2)), u ≫ (E'.join h o).total =
            (E.join h o).total ≫
              (R.colour n).map ((sheafRelabel ψ).map v ⊗ₘ (sheafRelabel φ).map a) := by
  have hb (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  obtain ⟨u, ⟨hu, h₁, h₂⟩, -⟩ := hP.existsUnique_hom_pair (𝟙 (pairColours r s)) (b₀ := (0 : Fin 2))
    (b₁ := (1 : Fin 2)) hb E'.fst E'.snd E'.isStronglyCocartesian_fst E'.isStronglyCocartesian_snd
    (E.fst ≫ (R.colour r).map a) (E.snd ≫ (R.colour s).map v)
    (isHomLift_comp E.isStronglyCocartesian_fst.toIsHomLift (R.isHomLift_colour a)
      ((Category.id_comp _).trans (Category.comp_id _).symm))
    (isHomLift_comp E.isStronglyCocartesian_snd.toIsHomLift (R.isHomLift_colour v)
      ((Category.id_comp _).trans (Category.comp_id _).symm)) (show (0 : Fin 2) ≠ 1 by decide)
  refine ⟨u, hu, h₁, h₂, fun {n φ ψ} h o => ?_⟩
  let p : E.labelled φ ψ ⟶ E'.labelled φ ψ := ⟨𝟙 (pairLabels φ ψ), u, hu⟩
  have e₁ : SheafOp.ofPart R φ (p ≫ E'.fstHom φ ψ) =
      (E.fstOp φ ψ).map ((sheafRelabel φ).map a) := by
    refine (congrArg (SheafOp.ofPart R φ) ?_).trans (SheafOp.ofPart_map R φ _ a)
    exact BaseChange.Hom.ext ((Category.id_comp _).trans (Category.comp_id _).symm) h₁
  have e₂ : SheafOp.ofPart R ψ (p ≫ E'.sndHom φ ψ) =
      (E.sndOp φ ψ).map ((sheafRelabel ψ).map v) := by
    refine (congrArg (SheafOp.ofPart R ψ) ?_).trans (SheafOp.ofPart_map R ψ _ v)
    exact BaseChange.Hom.ext ((Category.id_comp _).trans (Category.comp_id _).symm) h₂
  have H : Operators.Disjoint ((E.sndOp φ ψ).map ((sheafRelabel ψ).map v)).positions
      ((E.fstOp φ ψ).map ((sheafRelabel φ).map a)).positions := by
    rw [OpTo.positions_map, OpTo.positions_map]
    exact E.disjoint φ ψ
  refine E'.comp_total_join h o (p := p) ?_ ((E'.ofHom_comp_join h o p e₁ e₂ H).trans
    ((OpTo.tensor_map (E.disjoint φ ψ) _ _).symm.trans
      (congrArg (OpTo.map · _) (E.ofHom_join h o).symm)))
  exact (congrArg Subtype.val (E.base_join h o)).trans (Category.id_comp _).symm

/-- A map to a pair of colours is a pair of maps. -/
theorem exists_hom (hP : HasTuples P) (E : SheafPair R A V) {Y : FactorisationOperad.{u + 1}}
    (f : Y ⟶ pairColours r s) {y : 𝒴} {a : y ⟶ (R.colour r).obj A} {v : y ⟶ (R.colour s).obj V}
    (ha : P.IsStronglyCocartesian (f ≫ positionMap (pairColours r s) (0 : Fin 2)) a)
    (hv : P.IsStronglyCocartesian (f ≫ positionMap (pairColours r s) (1 : Fin 2)) v) :
    ∃ q : y ⟶ E.tuple, P.IsStronglyCocartesian f q ∧ q ≫ E.fst = a ∧ q ≫ E.snd = v :=
  exists_hom_couple f hP E.isStronglyCocartesian_fst E.isStronglyCocartesian_snd ha hv

end SheafPair

end Pairs

variable (R) in
/-- A tuple of the colours of three sheaves. -/
structure SheafTriple (A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} r)))
    (V : ColoursQCoh hm (spreadPrestack X W (Labels.{u} s)))
    (U : ColoursQCoh hm (spreadPrestack X W (Labels.{u} t))) where
  /-- The tuple. -/
  tuple : 𝒴
  /-- Its first colour. -/
  fst : tuple ⟶ (R.colour r).obj A
  /-- Its second colour. -/
  snd : tuple ⟶ (R.colour s).obj V
  /-- Its third colour. -/
  trd : tuple ⟶ (R.colour t).obj U
  isStronglyCocartesian_fst :
    P.IsStronglyCocartesian (positionMap (tripleColours r s t) (0 : Fin 3)) fst
  isStronglyCocartesian_snd :
    P.IsStronglyCocartesian (positionMap (tripleColours r s t) (1 : Fin 3)) snd
  isStronglyCocartesian_trd :
    P.IsStronglyCocartesian (positionMap (tripleColours r s t) (2 : Fin 3)) trd

namespace SheafTriple

variable {U : ColoursQCoh hm (spreadPrestack X W (Labels.{u} t))} (E : SheafTriple R A V U)

theorem obj_tuple : P.obj E.tuple = tripleColours r s t :=
  have := E.isStronglyCocartesian_fst
  IsHomLift.domain_eq P (positionMap (tripleColours r s t) (0 : Fin 3)) E.fst

variable (ω₁ : Fin (r + 1) → Fin (n + 1)) (ω₂ : Fin (s + 1) → Fin (n + 1))
  (ω₃ : Fin (t + 1) → Fin (n + 1))

/-- The tuple with common labels. -/
abbrev labelled : BaseChange (CommonLabels.forget (Fin (n + 1))) P :=
  ⟨tripleLabels ω₁ ω₂ ω₃, E.tuple, E.obj_tuple⟩

/-- The first colour, at the common labels. -/
def fstHom : E.labelled ω₁ ω₂ ω₃ ⟶ (relabelObjects ω₁).obj ((R.point r).obj A) :=
  ⟨⟨positionMap (tripleColours r s t) (0 : Fin 3), fun (a : Fin 3) _ h _ => match a, h with
    | 0, _ => rfl⟩, E.fst, E.isStronglyCocartesian_fst.toIsHomLift⟩

/-- The second colour, at the common labels. -/
def sndHom : E.labelled ω₁ ω₂ ω₃ ⟶ (relabelObjects ω₂).obj ((R.point s).obj V) :=
  ⟨⟨positionMap (tripleColours r s t) (1 : Fin 3), fun (a : Fin 3) _ h _ => match a, h with
    | 1, _ => rfl⟩, E.snd, E.isStronglyCocartesian_snd.toIsHomLift⟩

/-- The third colour, at the common labels. -/
def trdHom : E.labelled ω₁ ω₂ ω₃ ⟶ (relabelObjects ω₃).obj ((R.point t).obj U) :=
  ⟨⟨positionMap (tripleColours r s t) (2 : Fin 3), fun (a : Fin 3) _ h _ => match a, h with
    | 2, _ => rfl⟩, E.trd, E.isStronglyCocartesian_trd.toIsHomLift⟩

/-- The first sheaf at the common labels. -/
abbrev fstOp : SheafOp R (E.labelled ω₁ ω₂ ω₃) ((sheafRelabel ω₁).obj A) :=
  SheafOp.ofPart R ω₁ (E.fstHom ω₁ ω₂ ω₃)

/-- The second sheaf at the common labels. -/
abbrev sndOp : SheafOp R (E.labelled ω₁ ω₂ ω₃) ((sheafRelabel ω₂).obj V) :=
  SheafOp.ofPart R ω₂ (E.sndHom ω₁ ω₂ ω₃)

/-- The third sheaf at the common labels. -/
abbrev trdOp : SheafOp R (E.labelled ω₁ ω₂ ω₃) ((sheafRelabel ω₃).obj U) :=
  SheafOp.ofPart R ω₃ (E.trdHom ω₁ ω₂ ω₃)

theorem disjoint_trd_snd : Disjoint (E.trdOp ω₁ ω₂ ω₃).positions (E.sndOp ω₁ ω₂ ω₃).positions := by
  refine (congrArg₂ Disjoint (SheafOp.positions_ofPart R _) (SheafOp.positions_ofPart R _)).mpr ?_
  refine Disjoint.comp (fun (i : Fin 3) => ?_) _
  match i with
  | 0 => exact .inl rfl
  | 1 => exact .inl rfl
  | 2 => exact .inr rfl

theorem disjoint_trd_fst : Disjoint (E.trdOp ω₁ ω₂ ω₃).positions (E.fstOp ω₁ ω₂ ω₃).positions := by
  refine (congrArg₂ Disjoint (SheafOp.positions_ofPart R _) (SheafOp.positions_ofPart R _)).mpr ?_
  refine Disjoint.comp (fun (i : Fin 3) => ?_) _
  match i with
  | 0 => exact .inl rfl
  | 1 => exact .inl rfl
  | 2 => exact .inr rfl

theorem disjoint_snd_fst : Disjoint (E.sndOp ω₁ ω₂ ω₃).positions (E.fstOp ω₁ ω₂ ω₃).positions := by
  refine (congrArg₂ Disjoint (SheafOp.positions_ofPart R _) (SheafOp.positions_ofPart R _)).mpr ?_
  refine Disjoint.comp (fun (i : Fin 3) => ?_) _
  match i with
  | 0 => exact .inl rfl
  | 1 => exact .inr rfl
  | 2 => exact .inl rfl

/-- The exterior product of the three sheaves. -/
abbrev op : SheafOp R (E.labelled ω₁ ω₂ ω₃)
    (((sheafRelabel ω₃).obj U ⊗ (sheafRelabel ω₂).obj V) ⊗ (sheafRelabel ω₁).obj A) :=
  ((E.trdOp ω₁ ω₂ ω₃).tensor (E.sndOp ω₁ ω₂ ω₃) (E.disjoint_trd_snd ω₁ ω₂ ω₃)).tensor
    (E.fstOp ω₁ ω₂ ω₃) (OpTo.disjoint_tensor_left _ (E.disjoint_trd_fst ω₁ ω₂ ω₃)
      (E.disjoint_snd_fst ω₁ ω₂ ω₃))

/-- The exterior product uses all positions. -/
theorem positions_op {f : tripleLabels.{u} ω₁ ω₂ ω₃ ⟶ CommonLabels.whole n}
    (hf : ∀ a : Fin 3, f.1.index a = some (0 : Fin 1)) : (E.op ω₁ ω₂ ω₃).positions =
      eqToHom (Functor.congr_obj (R.read_comp n) (E.labelled ω₁ ω₂ ω₃)) ≫
        FactorisationOperad.toFinPtd.map f.1 := by
  refine (OpTo.positions_tensor _).trans ((congrArg₂ Operators.union
    ((OpTo.positions_tensor _).trans (congrArg₂ Operators.union (SheafOp.positions_ofPart R _)
      (SheafOp.positions_ofPart R _))) (SheafOp.positions_ofPart R _)).trans ?_)
  refine (congrArg (Operators.union · _) (comp_union _ _ _).symm).trans
    ((comp_union _ _ _).symm.trans
      (congrArg (_ ≫ ·) (funext fun (i : Fin 3) => Eq.trans ?_ (hf i).symm)))
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl

variable {ω₁ ω₂ ω₃}

/-- There is one map to the colour of the exterior product in each order. -/
theorem existsUnique_total {f : tripleLabels.{u} ω₁ ω₂ ω₃ ⟶ CommonLabels.whole n}
    (hf : ∀ a : Fin 3, f.1.index a = some (0 : Fin 1)) :
    ∃! c : E.labelled ω₁ ω₂ ω₃ ⟶ (R.point n).obj _, c.base = f ∧
      SheafOp.ofHom R c = E.op ω₁ ω₂ ω₃ :=
  SheafOp.existsUnique_ofHom R f (E.positions_op ω₁ ω₂ ω₃ hf)

variable (R A V U) in
/-- There are such tuples. -/
theorem nonempty (hP : HasTuples P) : Nonempty (SheafTriple R A V U) := by
  obtain ⟨T, π, -, hπ⟩ := hP.exists_tuple (tripleColours r s t) (fun b : Fin 3 => match b with
    | 0 => (R.colour r).obj A
    | 1 => (R.colour s).obj V
    | 2 => (R.colour t).obj U) fun b : Fin 3 => match b with
      | 0 => ((R.point r).obj A).obj_total
      | 1 => ((R.point s).obj V).obj_total
      | 2 => ((R.point t).obj U).obj_total
  exact ⟨⟨T, π (0 : Fin 3), π (1 : Fin 3), π (2 : Fin 3), hπ (0 : Fin 3), hπ (1 : Fin 3),
    hπ (2 : Fin 3)⟩⟩

end SheafTriple

end SatakeTheory.MainEquivalence
