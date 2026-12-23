import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.DeRham.FormsDimension
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Rigidified.ConnectionSection

/-!
# The connection on a torsor given by a connection on its line

A connection along `X` on the line of a torsor of the multiplicative group on `X × S` moves the
generators of the line, and so gives exactly one connection along `X` on the torsor.

## Main results

* `AlgebraicGeometry.SchemeTorsor.exists_chartCover`: covers by charts with generators.
* `AlgebraicGeometry.SchemeTorsor.connectionAlongFst_ext`: connections with one transport.
* `AlgebraicGeometry.SchemeTorsor.existsUnique_connectionAlongFst`: the connection on the torsor.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
  DerivedGeometry AlgebraicGeometry.Scheme.diagonalNeighbourhood
open ClassicalLanglands hiding associatedBundle
open SatakeTheory.RankOne.ClassicalLanglands
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst (onDiagonal onDiagonal_ofPullback)
open SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst (le_firstDiag_preimage)

namespace SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.SchemeTorsor

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

open _root_.AlgebraicGeometry.Scheme.Modules (IsGenerator)

/-- The transport of a connection is the inverse of its identification followed by the
projection. -/
theorem transport_hom_eq {B : Scheme.{u}} {G : Over B} [GrpObj G] {X S : Over B}
    [IsSeparated X.hom] {P : SchemeTorsor G (X ⊗ S)} (c : P.ConnectionAlongFst) :
    c.transport.hom = c.iso.inv.hom ≫ P.pullbackFst (firstSnd X ▷ S) :=
  rfl

/-- An isomorphism of inverse images that is the identity on the diagonal gives a connection with
the transport of its inverse. -/
theorem exists_connection_of_iso {B : Scheme.{u}} {G : Over B} [GrpObj G] {X S : Over B}
    [IsSeparated X.hom] {P : SchemeTorsor G (X ⊗ S)}
    (e : P.pullback (firstFst X ▷ S) ≅ P.pullback (firstSnd X ▷ S))
    (h : P.sectionLift (firstDiag X ▷ S) (firstFst X ▷ S) firstDiag_whisker_fst ≫ e.hom.hom =
      P.sectionLift (firstDiag X ▷ S) (firstSnd X ▷ S) firstDiag_whisker_snd) :
    ∃ c : P.ConnectionAlongFst,
      c.transport.hom = e.hom.hom ≫ P.pullbackFst (firstSnd X ▷ S) := by
  refine ⟨⟨e.symm, ?_⟩, transport_hom_eq _⟩
  rw [IsIdOnSection, ← h, Category.assoc, Iso.symm_hom, ← comp_hom, e.hom_inv_id, id_hom,
    Category.comp_id]

variable {k : Type u} [Field k] {X S : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {P : SchemeTorsor (multiplicativeGroup k) (X ⊗ S)}

/-- Connections on a torsor with one transport are equal. -/
theorem connectionAlongFst_ext {c c' : P.ConnectionAlongFst}
    (h : c.transport.hom = c'.transport.hom) : c = c' := by
  have e : c.iso.inv = c'.iso.inv := SchemeTorsor.Hom.ext
    ((P.isPullback_pullbackFst (firstSnd X ▷ S)).hom_ext h
      (c.iso.inv.hom_proj.trans c'.iso.inv.hom_proj.symm))
  exact ConnectionAlongFst.ext (Iso.symm_eq_iff.1 (Iso.ext e))

/-- The inclusion of the torsor on the diagonal. -/
theorem onDiagonal_hom_eq_sectionLift :
    (onDiagonal P).hom =
      P.sectionLift (firstDiag X ▷ S) (firstFst X ▷ S) firstDiag_whisker_fst := by
  refine (P.isPullback_pullbackFst (firstFst X ▷ S)).hom_ext ?_ ?_
  · rw [sectionLift_fst]
    exact onDiagonal_ofPullback P
  · rw [sectionLift_proj]
    exact (onDiagonal P).isPullback.w

variable [SmoothOfRelativeDimension 1 X.hom] [Smooth X.hom]

omit [IsSeparated X.hom] in
variable (P) in
/-- A cover by opens over charts on which the line has generators. -/
theorem exists_chartCover :
    ∃ (O : (X ⊗ S).left → (X ⊗ S).left.Opens) (V : (X ⊗ S).left → X.left.Opens)
      (_ : ∀ z, IsAffineOpen (V z))
      (_ : ∀ z, CoordinateSystem k Γ(X.left, V z) (Fin 1))
      (_ : ∀ z, O z ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ V z) (e : ∀ z,
        Γ(P.characterLine, O z)),
      (∀ z, z ∈ O z) ∧ ∀ z, IsGenerator P.characterLine (e z) := by
  obtain ⟨W, s, -, hW, hs⟩ := exists_generators P
  choose V _ hxV hV hb using fun z : (X ⊗ S).left =>
    exists_coordinateChart_of_relativeDimension X 1 (U := ⊤)
      (Set.mem_univ ((SemiCartesianMonoidalCategory.fst X S).left z))
  exact ⟨fun z => W z ⊓ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ V z, V, hV, fun z =>
    (hb z).some,
    fun z => inf_le_right, fun z => P.characterLine.res inf_le_left (s z),
    fun z => ⟨hW z, hxV z⟩, fun z => (hs z).res inf_le_left⟩

variable [CharZero k] (C : ConnectionAlong (SemiCartesianMonoidalCategory.fst X S)
    (SemiCartesianMonoidalCategory.snd X S) P.characterLine)

omit [SmoothOfRelativeDimension 1 X.hom] [Smooth X.hom] in
/-- The moved section of a generator is a generator. -/
theorem isGenerator_connectionSection {U : X.left.Opens} (hU : IsAffineOpen U)
    (c : CoordinateSystem k Γ(X.left, U) (Fin 1)) {W : (X ⊗ S).left.Opens}
    (hW : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ U) {s : Γ(P.characterLine, W)}
    (hs : IsGenerator P.characterLine s) :
    IsGenerator (P.pullback (firstFst X ▷ S)).characterLine (connectionSection C hU c hW s) := by
  obtain ⟨D, -, hprop⟩ := exists_chartDerivative S hU c
  obtain ⟨a, ha⟩ := (hs W le_rfl).2 (C.act hW (coordinateField hU c le_rfl 0) s)
  dsimp only at ha
  rw [Scheme.Modules.res_self] at ha
  rw [connectionSection, ← ha, pullLine_smul, smul_smul]
  nth_rw 1 [← one_smul Γ((firstOver X ⊗ S).left, (firstFst X ▷ S).left ⁻¹ᵁ W) (plainSection s)]
  rw [← add_smul]
  refine (isGenerator_pullLine _ le_rfl hs).unit_smul (IsNilpotent.isUnit_one_add ⟨2, ?_⟩)
  rw [mul_pow, pow_two (chartForm c hW), (hprop W hW).1, zero_mul]

/-- **The map over the second projection moving generators as the connection does.** -/
theorem exists_isTransportConnection :
    ∃ τ : MapOver (firstSnd X ▷ S) (P.pullback (firstFst X ▷ S)) P,
      IsTransportConnection C τ := by
  obtain ⟨O, V, hV, b, hOV, e, hO, he⟩ := exists_chartCover P
  have hcov : IsOpenCover O := top_le_iff.1 fun z _ => Opens.mem_iSup.2 ⟨z, hO z⟩
  let L := (P.pullback (firstFst X ▷ S)).characterLine
  let F := fun i => connectionSection C (hV i) (b i) (hOV i) (e i)
  obtain ⟨τ, hτ, -⟩ := existsUnique_pullLine (Q := P.pullback (firstFst X ▷ S))
    (f := firstSnd X ▷ S) hcov he (fun i => L.res (preimage_firstFst_whisker (O i)) (F i))
    (fun i => (isGenerator_connectionSection C (hV i) (b i) (hOV i) (he i)).res _)
    fun i j W hi hj r hr => by
    have h₁ : ∀ (i : (X ⊗ S).left) (hi : W ≤ O i),
        L.res ((firstSnd X ▷ S).left.preimage_mono hi)
            (L.res (preimage_firstFst_whisker (O i)) (F i)) =
          L.res (preimage_firstFst_whisker W)
            (connectionSection C (hV i) (b i) (hi.trans (hOV i))
              (P.characterLine.res hi (e i))) := fun i hi => by
      rw [← res_connectionSection C (hV i) (b i) (hOV i) hi]
      exact (Scheme.Modules.res_res _ _ _).trans (Scheme.Modules.res_res _ _ _).symm
    rw [h₁ i hi, h₁ j hj, hr,
      connectionSection_eq C (hV i) (b i) (hV j) (b j) (hi.trans (hOV i)),
      connectionSection_smul, Scheme.Modules.res_smul]
    refine congrArg (· • _) ?_
    exact ConcreteCategory.congr_hom (Scheme.Hom.appLE_map (firstSnd X ▷ S).left
      (preimage_firstSnd_whisker W) (homOfLE (preimage_firstFst_whisker W)).op) r
  refine ⟨τ, isTransportConnection_of_cover C τ O (fun z => ⟨z, hO z⟩) V hV b hOV e he
    fun i => ?_⟩
  refine (map_pullLine τ le_rfl (preimage_firstSnd_whisker (O i)) (e i)).symm.trans ?_
  rw [hτ i]
  exact (Scheme.Modules.res_res _ _ _).trans (Scheme.Modules.res_self _)

omit [SmoothOfRelativeDimension 1 X.hom] [Smooth X.hom] in
/-- The moved section restricts to the section on the diagonal. -/
theorem pullLine_onDiagonal_connectionSection {U : X.left.Opens} (hU : IsAffineOpen U)
    (c : CoordinateSystem k Γ(X.left, U) (Fin 1)) {W W' : (X ⊗ S).left.Opens}
    (hW : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ U) (i : W' ≤ W)
    (h : W' ≤ (firstDiag X ▷ S).left ⁻¹ᵁ (firstFst X ▷ S).left ⁻¹ᵁ W)
    (s : Γ(P.characterLine, W)) :
    pullLine (onDiagonal P) h (connectionSection C hU c hW s) = P.characterLine.res i s := by
  have hg : ClassicalLanglands.pullSection (firstDiag X ▷ S) h (chartForm c hW) = 0 := by
    obtain ⟨D, -, hprop⟩ := exists_chartDerivative S hU c
    rw [← InvariantFrame.map_pullSection (firstDiag X ▷ S) (le_firstDiag_preimage W) i,
      (hprop W hW).2.1, map_zero]
  have hid : W' ≤ (𝟙 (X ⊗ S) : X ⊗ S ⟶ X ⊗ S).left ⁻¹ᵁ W := i
  rw [connectionSection, map_add, pullLine_smul, hg, zero_smul, add_zero,
    ← pullLine_compOver (onDiagonal P) (MapOver.ofPullback P (firstFst X ▷ S))
      firstDiag_whisker_fst le_rfl h hid]
  exact (pullLine_congr (m' := MapOver.idMap P rfl) (onDiagonal_ofPullback P) hid hid s).trans
    (pullLine_idMap rfl hid i s)

/-- A map moving sections as a connection does is the identity on the diagonal. -/
theorem onDiagonal_comp_of_isTransportConnection
    {τ : MapOver (firstSnd X ▷ S) (P.pullback (firstFst X ▷ S)) P}
    (hτ : IsTransportConnection C τ) : (onDiagonal P).hom ≫ τ.hom = 𝟙 _ := by
  obtain ⟨O, V, hV, b, hOV, e, hO, he⟩ := exists_chartCover P
  have hcov : IsOpenCover O := top_le_iff.1 fun z _ => Opens.mem_iSup.2 ⟨z, hO z⟩
  suffices h : (onDiagonal P).compOver τ firstDiag_whisker_snd = MapOver.idMap P rfl from
    congrArg MapOver.hom h
  refine mapOver_ext_pullLine hcov he fun i => ?_
  have i₀ : (𝟙 (X ⊗ S) : X ⊗ S ⟶ X ⊗ S).left ⁻¹ᵁ O i ≤ O i := fun _ hz => hz
  have hd : (𝟙 (X ⊗ S) : X ⊗ S ⟶ X ⊗ S).left ⁻¹ᵁ O i ≤
      (firstDiag X ▷ S).left ⁻¹ᵁ (firstFst X ▷ S).left ⁻¹ᵁ O i :=
    i₀.trans (le_firstDiag_preimage (O i))
  rw [pullLine_compOver (onDiagonal P) τ firstDiag_whisker_snd (preimage_firstSnd_whisker (O i))
    hd le_rfl, pullLine_idMap rfl le_rfl i₀]
  exact (congrArg (pullLine (onDiagonal P) hd) (hτ (V i) (hV i) (b i) (O i) (hOV i) (e i))).trans
    (pullLine_onDiagonal_connectionSection C (hV i) (b i) (hOV i) i₀ hd (e i))

omit [SmoothOfRelativeDimension 1 X.hom] [Smooth X.hom] [CharZero k] in
/-- A map over the second projection that is the identity on the diagonal is the transport of a
connection on the torsor. -/
theorem exists_connectionAlongFst_of_diagonal
    (τ : MapOver (firstSnd X ▷ S) (P.pullback (firstFst X ▷ S)) P)
    (h : (onDiagonal P).hom ≫ τ.hom = 𝟙 _) :
    ∃ c : P.ConnectionAlongFst, c.transport.hom = τ.hom := by
  obtain ⟨e₀, he₀⟩ : ∃ e : P.pullback (firstFst X ▷ S) ≅ P.pullback (firstSnd X ▷ S),
      e.hom.hom ≫ P.pullbackFst (firstSnd X ▷ S) = τ.hom :=
    ⟨_, isoPullback_hom_fst τ.hom τ.isPullback τ.act_hom⟩
  have hlift : P.sectionLift (firstDiag X ▷ S) (firstFst X ▷ S) firstDiag_whisker_fst ≫
      e₀.hom.hom =
        P.sectionLift (firstDiag X ▷ S) (firstSnd X ▷ S) firstDiag_whisker_snd := by
    refine (P.isPullback_pullbackFst (firstSnd X ▷ S)).hom_ext ?_ ?_
    · rw [Category.assoc, he₀, sectionLift_fst, ← onDiagonal_hom_eq_sectionLift, h]
    · rw [Category.assoc, sectionLift_proj, e₀.hom.hom_proj, sectionLift_proj]
  obtain ⟨c, hc⟩ := exists_connection_of_iso e₀ hlift
  exact ⟨c, hc.trans he₀⟩

/-- **A connection on the line gives exactly one connection on the torsor.** -/
theorem existsUnique_connectionAlongFst :
    ∃! c : P.ConnectionAlongFst, IsTransportConnection C c.transport := by
  obtain ⟨τ, hτ⟩ := exists_isTransportConnection C
  obtain ⟨c, hc⟩ := exists_connectionAlongFst_of_diagonal τ
    (onDiagonal_comp_of_isTransportConnection C hτ)
  refine ⟨c, fun U hU b W hW s => (pullLine_congr hc _ _ s).trans (hτ U hU b W hW s),
    fun c' hc' => connectionAlongFst_ext ?_⟩
  obtain ⟨O, V, hV, b, hOV, e, hO, he⟩ := exists_chartCover P
  refine Eq.trans ?_ hc.symm
  have hcov : IsOpenCover O := top_le_iff.1 fun z _ => Opens.mem_iSup.2 ⟨z, hO z⟩
  refine congrArg MapOver.hom (mapOver_ext_pullLine hcov he fun i => ?_)
  rw [← map_pullLine c'.transport (preimage_firstSnd_whisker (O i))
      (preimage_firstFst_whisker (O i)),
    ← map_pullLine τ (preimage_firstSnd_whisker (O i)) (preimage_firstFst_whisker (O i))]
  exact congrArg _ ((hc' (V i) (hV i) (b i) (O i) (hOV i) (e i)).trans
    (hτ (V i) (hV i) (b i) (O i) (hOV i) (e i)).symm)

end SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor

end
