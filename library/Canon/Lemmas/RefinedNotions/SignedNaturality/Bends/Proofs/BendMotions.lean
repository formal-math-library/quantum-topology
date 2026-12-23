/-
Bends of theories of necks commute with sewn diffeomorphisms.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.BendCoherence
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.SurfaceNecks
import Canon.Lemmas.RefinedNotions.SignedNaturality.Interface.Proofs.CarriedSystem
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.BendMotions

/-!
# Bends and diffeomorphisms

A diffeomorphism of a surface that is a rotation by a sign in the coordinate of a disc is sewn to a
turn of the torus.  Bends commute with the morphisms of the two diffeomorphisms.

## Main results

* `RefinedNotions.SignedNaturality.IsSystemMap.isCarried_of_eq`: one path for circles and their images.
* `RefinedNotions.SignedNaturality.SurfaceNecks.comp_carryHom_of_isBendHom`: a vertex and its image.
* `RefinedNotions.SignedNaturality.SurfaceNecks.comp_carryHom`: all vertices.
-/

open CategoryTheory Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality Bruschlinsky
open FurtherProofs.FloerNaturality hiding IsBend IsBendHom vertexIso
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff Topology ENNReal NNReal

universe u v

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {E : PointedDiagram} {X : SurfaceMotion E} {m : Fin E.k} {f : Flavour}
  {S S₁ : TupleSystem E}
  {Q Q₁ : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) → Set (Fin N) → Set (Fin N) → Prop}
  {a₀ b₀ a₁ b₁ : CircleFamily E} {κ κ₁ : H1 E.Surface} [Fact (1 ≤ (3 : ℝ≥0∞))]

section Paths

variable (M : IsSystemMap X.map m κ S Q a₀ b₀ m κ₁ S₁ Q₁ a₁ b₁) {u : CircleVertex m f S Q a₀ b₀}
  {w : CircleVertex m f S₁ Q₁ a₁ b₁}
  (hl : (range fun i => range (X.map ∘ u.lower i)) = range (range ∘ w.lower))
  (hu : (range fun i => range (X.map ∘ u.upper i)) = range (range ∘ w.upper))
include M hl hu

/-- The circles of a vertex and their images. -/
theorem IsSystemMap.isCarriedDiagram : IsCarriedDiagram (withCircles u.isLower u.isUpper u.crosses)
    (withCircles w.isLower w.isUpper w.crosses) X.map :=
  ⟨M.one, M.one, M.orientation, fun k k' => by
    have : Subsingleton (Fin E.k) := by rw [M.one]; infer_instance
    rw [Subsingleton.elim k' k]
    exact congrFun X.comp_w k, hl, hu⟩

/-- The generators of a vertex and their images. -/
theorem IsSystemMap.exists_carries (x : (withCircles u.isLower u.isUpper u.crosses).Generator)
    (hx : x ∈ {x : (withCircles u.isLower u.isUpper u.crosses).Generator |
      x.1 ∈ S u.lower u.upper}) : (M.isCarriedDiagram hl hu).generatorEquiv x ∈
        {x : (withCircles w.isLower w.isUpper w.crosses).Generator | x.1 ∈ S₁ w.lower w.upper} :=
  M.mem u.isLower u.isUpper u.crosses u.related_lower u.related_upper w.isLower w.isUpper hl hu x.2
    hx ((M.isCarriedDiagram hl hu).carries_iff.2 rfl)

/-- **One path** for the circles of a vertex and for their images. -/
theorem IsSystemMap.isCarried_of_eq (hQ : IsSidedClass m S Q)
    {q : CirclePath S u.isLower u.isUpper u.crosses (X.marked w.surface)}
    (hq : q.2.1 = w.path.2.1) : IsCarried X.map q w.path :=
  ⟨M.isCarriedDiagram hl hu, M.exists_carries hl hu, hQ.isClassClosed u, .refl _,
    ⟨mdifferentiable_id, mdifferentiable_id⟩, fun _ => rfl,
    hq ▸ (M.isCarriedDiagram hl hu).intertwinesPaths w.path.2.1⟩

end Paths

namespace SurfaceNecks

variable {C : Type u} [Category.{v} C] {T : SurfaceTheory f C} (B : SurfaceNecks T)
  {N : NeckPlace E} {c : BoundaryCoordinates E.Surface 1}
  {hc : IsShrunkCoordinate c N.coord (1 / 2)} {X' : SurfaceMotion (N.model hc)} {σ : ℂ}
  {θ : AngleTorus → AngleTorus} (hθ : IsTorusTurn θ σ)
  (hXo : ∀ x ∈ (oldMap c).source, X'.map (oldMap c x) = oldMap c (X.map x))
  (hXn : ∀ y ∈ (newMap c).source, X'.map (newMap c y) = newMap c (θ y))
  {κ' κ₁' : H1 (N.model hc).Surface} (h : IsClassOver c κ κ') (h₁ : IsClassOver c κ₁ κ₁')
  (hC : X.Carries m S Q a₀ b₀ S₁ Q₁ a₁ b₁) {S' S₁' : TupleSystem (N.model hc)}
  {Q' Q₁' : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily (N.model hc)) → Set (Fin n) → Set (Fin n) →
    Prop} {a₀' b₀' a₁' b₁' : CircleFamily (N.model hc)}
  {hB : N.Bends hc m S Q a₀ b₀ S' Q' a₀' b₀'} {hB₁ : N.Bends hc m S₁ Q₁ a₁ b₁ S₁' Q₁' a₁' b₁'}
  {hQ' : IsSidedClass (E := N.model hc) m S' Q'}
  {hR' : HasReferences (E := N.model hc) m Q' a₀' b₀'}
  {hQ₁' : IsSidedClass (E := N.model hc) m S₁' Q₁'}
  {hR₁' : HasReferences (E := N.model hc) m Q₁' a₁' b₁'}
  (M' : IsSystemMap (P := N.model hc) (Q := N.model hc) X'.map m κ' S' Q' a₀' b₀' m κ₁' S₁' Q₁' a₁'
    b₁')

include hθ hXo hXn in
/-- **Bend morphisms of a vertex and of its image.** -/
theorem comp_carryHom_of_isBendHom
    (hX : ∀ x ∈ (N.coord.coord 0).source, X.map x ∈ (N.coord.coord 0).source ∧
      N.coord.coord 0 (X.map x) = σ * N.coord.coord 0 x) {u : CircleVertex m f S Q a₀ b₀}
    (M : MovedPath X S₁ u) (hu : M.source.IsGood N) (hu₁ : (M.target hC).IsGood N)
    (hV : (markedData (D := withCircles u.isLower u.isUpper u.crosses) (X.marked M.surface)
      M.path.1).nearDiagonal = (markedData (D := withCircles (X.isDiagramFamily u.isLower)
        (X.isDiagramFamily u.isUpper) (X.crosses u.isLower u.isUpper u.crosses)) M.surface
          M.image.1).nearDiagonal)
    (hg : (markedData (D := withCircles u.isLower u.isUpper u.crosses) (X.marked M.surface)
      M.path.1).metric = (markedData (D := withCircles (X.isDiagramFamily u.isLower)
        (X.isDiagramFamily u.isUpper) (X.crosses u.isLower u.isUpper u.crosses)) M.surface
          M.image.1).metric)
    (hr : IsCarried X.map M.source.path (M.target hC).path) (hκ)
    {v' : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀'}
    {v₁' : CircleVertex (E := N.model hc) m f S₁' Q₁' a₁' b₁'} {φ φ₁}
    (hφ : (B.on hc m h).IsBendHom hB hQ' hR' hu v' φ)
    (hφ₁ : (B.on hc m h₁).IsBendHom hB₁ hQ₁' hR₁' hu₁ v₁' φ₁) :
    φ ≫ T.carryHom M' hQ' hR' hQ₁' hR₁' v' v₁' = T.carry m m hr hκ ≫ φ₁ := by
  have hφ' : (B.on hc m h).IsBendOver hB hQ' hR' hu (X.marked M.surface) M.image.2.1 v' φ :=
    M.path_eq ▸ hφ
  have hP₀ := isTorusStructure_pulledStructure (φ := .refl 𝓘(ℝ, ℂ) AngleTorus ∞) fun _ _ => rfl
  have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
  obtain ⟨U, hU, K, hne⟩ := exists_isNeckOver (N := hu₁.place) (hc := hc) hu₁.isQuiet hu₁.isQuiet
    hu₁.isKeptBy M.image.2.2.1 M.image.2.2.1 hP₀
  obtain ⟨δ₁, hδ₁, k₁⟩ := hφ₁ U hU K 1 h1 _ hP₀
  obtain ⟨δ, hδ, k⟩ := hφ' _ (hθ.preimage_mem_nhds hc.target hU) K 1 h1 _ (hP₀.turned hθ)
  obtain ⟨b, hb, hbm⟩ := exists_between (lt_min (lt_min hδ₁ hδ) (by norm_num : (0 : ℝ) < 1 / 64))
  obtain ⟨hbm, hb'⟩ := lt_min_iff.1 hbm
  obtain ⟨hbδ₁, hbδ⟩ := lt_min_iff.1 hbm
  obtain ⟨W, R, hN, A₁, hA₁⟩ := hne b ⟨hb, hb'.le⟩
  have hN := (hN b ⟨le_rfl, hb'.le⟩).1
  obtain ⟨O₁, hO₁, k₁⟩ := k₁ b ⟨hb, hbδ₁⟩ W R hN A₁ hA₁
  have hl := SurfaceMotion.range_family_addCircle hθ hXo hXn hu.lower (.inl rfl)
  have hup := SurfaceMotion.range_family_addCircle hθ hXo hXn hu.upper (.inr rfl)
  obtain ⟨A', hA', -⟩ := exists_data_through (P := hu.place.model hc) (Q := hu₁.place.model hc)
    X'.isOrientationPreservingOn rfl hl hup (fun k => ⟨k, (congrFun X'.comp_w k).symm⟩) A₁
  obtain ⟨O, hO, k⟩ := k b ⟨hb, hbδ⟩ (X'.marked W) R (hN.turned hθ hX hXo hXn hV hg) A'
    (hA' W R hA₁)
  obtain ⟨q₁, hq₁, hq⟩ := exists_lowPath_mem (D := hu₁.place.model hc) (hu₁.gens S₁') hA₁
    (inter_mem hO₁ hO)
  let t₁ := hu₁.bend hB₁ ⟨A₁, q₁⟩
  have hmem := M'.exists_carries (u := hu.bend hB (X := W) (nonempty_pathDatum _ _).some) (w := t₁)
    hl hup
  let q : LowPath A' 3 (hu.gens S') (X'.marked W) :=
    ⟨q₁.1, hA' W q₁.1 q₁.2.1, isLowRegular_through (P := hu.place.model hc)
      (Q := hu₁.place.model hc) X'.isOrientationPreservingOn rfl hl hup
        (fun x hx => ⟨_, hmem x hx, IsCarriedDiagram.carries_iff _ |>.2 rfl⟩) q₁.2.2⟩
  obtain ⟨i₁, hi₁, rfl⟩ := k₁ q₁ hq₁
  obtain ⟨i, hi, rfl⟩ := k q hq
  let t := hu.bend hB ⟨A', q⟩
  have ht : IsCarried (P := N.model hc) (Q := N.model hc) X'.map t.path t₁.path :=
    M'.isCarried_of_eq (u := t) (w := t₁) hl hup hQ' rfl
  have e := B.comp_carry h h₁ hθ hX hXo hXn hu.lower hu.upper hr ht hκ
    (M'.agreeOn.of_areEquivalentFamilies t.related_lower t.related_upper) hi hi₁
  have e₁ := T.vertexIso_comp_carryHom M' hQ' hR' hQ₁' hR₁' t v' v₁'
  have e₂ := T.carryHom_comp_vertexIso M' hQ' hR' hQ₁' hR₁' t t₁ v₁'
  let j := ((T.on (N.model hc) m κ₁').vertexIso hQ₁' hR₁' t₁ v₁').hom
  have e₃ := congrArg (· ≫ j)
    (T.carryHom_eq_carryVertex M' hQ' hR' hQ₁' hR₁' (v := t) (w := t₁) ht)
  exact (Category.assoc _ _ _).trans ((congrArg (i ≫ ·) (e₁.trans (e₂.symm.trans e₃))).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ j) e).trans (Category.assoc _ _ _))))

include hθ hXo hXn hC in
/-- **Bends and diffeomorphisms**: bends of vertices commute with the morphisms of two sewn
diffeomorphisms. -/
theorem comp_carryHom {L L₀ : NeckPlace E} {l : ℝ}
    (hX : ∀ x ∈ (L.coord.coord 0).source, X.map x ∈ (L.coord.coord 0).source ∧
      L.coord.coord 0 (X.map x) = σ * L.coord.coord 0 x)
    (hL : IsShrunkCoordinate L.coord L₀.coord (1 / 2)) (hN : IsShrunkCoordinate N.coord L.coord l)
    (M : IsSystemMap X.map m κ S Q a₀ b₀ m κ₁ S₁ Q₁ a₁ b₁)
    {hQ : IsSidedClass m S Q} {hR : HasReferences m Q a₀ b₀} {hQ₁ : IsSidedClass m S₁ Q₁}
    {hR₁ : HasReferences m Q₁ a₁ b₁}
    (H : ∀ X : SurfaceMotion E, X.IsTrivial → X.Carries m S Q a₀ b₀ S Q a₀ b₀)
    {v : CircleVertex m f S Q a₀ b₀} {v' : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀'}
    {v₁ : CircleVertex m f S₁ Q₁ a₁ b₁}
    {v₁' : CircleVertex (E := N.model hc) m f S₁' Q₁' a₁' b₁'} {g g₁}
    (hg : (B.on hc m h).IsBend L hQ hR hB hQ' hR' v v' g)
    (hg₁ : (B.on hc m h₁).IsBend L hQ₁ hR₁ hB₁ hQ₁' hR₁' v₁ v₁' g₁) :
    g ≫ T.carryHom M' hQ' hR' hQ₁' hR₁' v' v₁' = T.carryHom M hQ hR hQ₁ hR₁ v v₁ ≫ g₁ := by
  obtain ⟨u, hu⟩ := v.exists_isGood hQ hR H hL
  obtain ⟨J, k, k₁, hV, hA⟩ := hu.exists_movedPath hX hθ hC
  have hr : IsCarried X.map J.source.path (J.target hC).path :=
    M.isCarried_of_eq (u := u) (w := J.target hC) rfl rfl hQ J.path_eq
  have key := B.comp_carryHom_of_isBendHom hθ hXo hXn h h₁ hC M' (SurfaceMotion.shrunk hθ hN hX) J
    (k.shrunk hN) (k₁.shrunk hN) hV hA hr (M.agreeOn.of_areEquivalentFamilies u.related_lower
      u.related_upper) (hg _ k _) (hg₁ _ k₁ _)
  rw [T.carryHom_eq M hQ hR hQ₁ hR₁ v v₁ (u := J.source) (x := J.target hC) hr]
  refine (cancel_epi ((T.on E m κ).vertexIso hQ hR J.source v).hom).1 ?_
  rw [← Category.assoc, key, Category.assoc, Category.assoc, ← Category.assoc
    ((T.on E m κ).vertexIso hQ hR J.source v).hom, (T.on E m κ).vertexIso_comp,
    (T.on E m κ).vertexIso_self]
  exact (Category.id_comp _).symm

end SurfaceNecks

end RefinedNotions.SignedNaturality
