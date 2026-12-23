import Canon.CobordismLurie.ComponentInclusion
import Canon.CobordismLurie.Tangential.Proofs.TopologicalModels
import Canon.Lemmas.FusionFieldTheory.FixedPoints.Connected
import Canon.Lemmas.HigherCat.Proofs.MetComponents
import Canon.Lemmas.HigherCat.SigmaWeakEquivalence

/-!
# Components of equivalent spaces with an action

A connected simplicial group `G` acts on every union of path components of a space on which it acts.
Spaces with an action of `G` that are equivalent over a space `Y` have equivalent parts over a union
of path components of `Y`.

Let two such spaces `F`, over `Y`, and `M` be given, and let `K` be equivalent to a union of path
components of `Y` and to one of `M`.  If over every path component of `K` these are joined by
equivariant maps from a third space with an action, then `G` acts on them in the same way.

## Main results

* `CobordismLurie.exists_map_of_components`: from the path components to the whole of `K`.
* `CobordismLurie.exists_areEquivalentOver_of_map`: the equivalence of the two actions.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat FusionFieldTheory

noncomputable section

namespace CobordismLurie

/-- The two ways of saying that a map includes a union of path components agree. -/
theorem isPathComponentInclusion_iff {A X : SSet.{u}} {f : A ⟶ X} :
    IsPathComponentInclusion f ↔ IsComponentwiseMono f :=
  ⟨fun h => ⟨h.1, fun _ s v => h.2 s v⟩, fun h => ⟨h.1, fun s v => h.2 _ s v⟩⟩

variable {G Y : SSet.{u}} [GrpObj G]

section Components

variable (hG : ∀ g : G _⦋0⦌, ∃ e : G _⦋1⦌, G.δ 1 e = oneApp G _ ∧ G.δ 0 e = g)

/-- A union of path components of a space with an action of a connected group. -/
def componentsMod (A : Mod SSet.{u} G) (S : Set (SSet.π₀ A.X)) : Mod SSet.{u} G :=
  let := componentsModObj hG S
  ⟨componentsSubcomplex A.X S⟩

/-- Its inclusion. -/
def componentsMod.ι (A : Mod SSet.{u} G) (S : Set (SSet.π₀ A.X)) : componentsMod hG A S ⟶ A where
  hom := (componentsSubcomplex A.X S).ι
  isModHom := (isModHom_iff_smulApp G _ _ _).2 fun _ _ _ => rfl

/-- It includes a union of path components. -/
theorem isPathComponentInclusion_ι (A : Mod SSet.{u} G) (S : Set (SSet.π₀ A.X)) :
    IsPathComponentInclusion (componentsMod.ι hG A S).hom :=
  isPathComponentInclusion_iff.2 (isComponentwiseMono_componentsSubcomplex S)

/-- An equivariant map into a union of path components. -/
def componentsMod.lift {P A : Mod SSet.{u} G} (f : P ⟶ A) {S : Set (SSet.π₀ A.X)}
    (h : SSet.Subcomplex.range f.hom ≤ componentsSubcomplex A.X S) : P ⟶ componentsMod hG A S where
  hom := SSet.Subcomplex.lift f.hom h
  isModHom := (isModHom_iff_smulApp G _ _ _).2 fun c g p =>
    Subtype.ext ((isModHom_iff_smulApp G _ _ _).1 f.isModHom c g p)

/-- The part of a space over `Y` over a union of path components of `Y`. -/
def componentsOver (P : Σ A : Mod SSet.{u} G, A.X ⟶ Y) (S : Set (SSet.π₀ Y)) :
    Σ A : Mod SSet.{u} G, A.X ⟶ Y :=
  ⟨componentsMod hG P.1 (SSet.mapπ₀ P.2 ⁻¹' S), (componentsMod.ι hG P.1 _).hom ≫ P.2⟩

/-- Equivalent spaces over `Y` have equivalent parts. -/
theorem AreEquivalentOver.componentsOver {P Q : Σ A : Mod SSet.{u} G, A.X ⟶ Y}
    (h : AreEquivalentOver P Q) (S : Set (SSet.π₀ Y)) :
    AreEquivalentOver (componentsOver hG P S) (componentsOver hG Q S) := by
  induction h with
  | rel P Q h =>
    obtain ⟨P, p⟩ := P
    obtain ⟨Q, q⟩ := Q
    obtain ⟨(f : P ⟶ Q), hf, (rfl : f.hom ≫ q = p)⟩ := h
    have e : ∀ c, c ∈ SSet.mapπ₀ (f.hom ≫ q) ⁻¹' S ↔ SSet.mapπ₀ f.hom c ∈ SSet.mapπ₀ q ⁻¹' S :=
      fun c => by rw [Set.mem_preimage, SSet.mapπ₀_comp_apply]; rfl
    refine .rel _ _ ⟨{ hom := componentsMap f.hom _ _ fun c hc => (e c).1 hc, isModHom := ?_ },
      isWeakEquivalence_componentsMap hf _ _ e, rfl⟩
    exact (isModHom_iff_smulApp G _ _ _).2 fun c g p =>
      Subtype.ext ((isModHom_iff_smulApp G _ _ _).1 f.isModHom c g p.1)
  | refl P => exact .refl _
  | symm P Q _ ih => exact .symm _ _ ih
  | trans P Q R _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

end Components

/-- Of two equivalent spaces over `Y` both are equivalent to `Y`, or none. -/
theorem AreEquivalentOver.isWeakEquivalence_iff {P Q : Σ A : Mod SSet.{u} G, A.X ⟶ Y}
    (h : AreEquivalentOver P Q) : IsWeakEquivalence P.2 ↔ IsWeakEquivalence Q.2 := by
  induction h with
  | rel P Q h =>
    obtain ⟨f, hf, h⟩ := h
    exact ⟨fun hP => IsWeakEquivalence.of_comp_left hf (h ▸ hP), fun hQ => h ▸ hf.comp hQ⟩
  | refl P => rfl
  | symm P Q _ ih => exact ih.symm
  | trans P Q R _ _ ih₁ ih₂ => exact ih₁.trans ih₂

section Coproduct

variable {ι : Type u}

/-- The coproduct of spaces with an action. -/
def sigmaMod (P : ι → Mod SSet.{u} G) : Mod SSet.{u} G :=
  let : ModObj G (sigmaSSet fun i => (P i).X) :=
    { smul :=
        { app := fun c => ↾fun x => ⟨x.2.1, smulApp G (P x.2.1).X x.1 x.2.2⟩
          naturality := fun c d θ => by
            ext x
            exact congrArg (Sigma.mk x.2.1) (map_smulApp G (P x.2.1).X θ x.1 x.2.2).symm }
      one_smul := by
        ext c x
        exact congrArg (Sigma.mk x.2.1) (oneApp_smulApp G (P x.2.1).X x.2.2)
      mul_smul := by
        ext c x
        exact congrArg (Sigma.mk x.2.1) (mulApp_smulApp G (P x.2.1).X x.1.1 x.1.2 x.2.2) }
  ⟨sigmaSSet fun i => (P i).X⟩

/-- An equivariant map out of a coproduct. -/
def sigmaMod.desc {P : ι → Mod SSet.{u} G} {A : Mod SSet.{u} G} (f : ∀ i, P i ⟶ A) :
    sigmaMod P ⟶ A where
  hom := sigmaDesc fun i => (f i).hom
  isModHom := (isModHom_iff_smulApp G _ _ _).2 fun c g p =>
    (isModHom_iff_smulApp G _ _ _).1 (f p.1).isModHom c g p.2

/-- A simplicial set is the coproduct of its path components. -/
theorem isIso_sigmaDesc_components (K : SSet.{u}) :
    IsIso (sigmaDesc fun c : SSet.π₀ K => (componentsSubcomplex K {c}).ι) := by
  have : ∀ L, IsIso ((sigmaDesc fun c : SSet.π₀ K => (componentsSubcomplex K {c}).ι).app L) := by
    refine fun L => (isIso_iff_bijective _).2 ⟨?_, fun x => ?_⟩
    · rintro ⟨c, x, hx⟩ ⟨d, y, hy⟩ (rfl : x = y)
      obtain rfl : c = d := (hx 0).symm.trans (hy 0)
      rfl
    · exact ⟨⟨SSet.π₀.mk (vertex (n := L.unop) x 0), x,
        mem_componentsSubcomplex_of_vertex 0 rfl⟩, rfl⟩
  exact NatIso.isIso_of_isIso_app _

end Coproduct

variable (hG : ∀ g : G _⦋0⦌, ∃ e : G _⦋1⦌, G.δ 1 e = oneApp G _ ∧ G.δ 0 e = g)
  [SSet.KanComplex Y] {A F M : Mod SSet.{u} G} {K : SSet.{u}} {κ : K ⟶ M.X} {θ : K ⟶ Y}

include hG

/-- **From the path components to the whole space.**  If over every path component of `K` an
equivalent space `L` has a map to a space `P` with an action that has equivariant maps to `F` and
`M`, then there is such a map from `K`. -/
theorem exists_map_of_components [SSet.KanComplex M.X] {ev : F.X ⟶ Y}
    (h : ∀ c : SSet.π₀ K, ∃ (P : Mod SSet.{u} G) (q : P ⟶ F) (Φ : P ⟶ M) (L : SSet.{u})
      (l : L ⟶ K) (s : L ⟶ P.X), SSet.KanComplex P.X ∧ Set.range (SSet.mapπ₀ l) = {c} ∧
        IsWeakEquivalence (toMetComponents l) ∧ IsWeakEquivalence (toMetComponents s) ∧
        HomotopyClass.mk (s ≫ q.hom ≫ ev) = HomotopyClass.mk (l ≫ θ) ∧
        HomotopyClass.mk (s ≫ Φ.hom) = HomotopyClass.mk (l ≫ κ)) :
    ∃ (P : Mod SSet.{u} G) (q : P ⟶ F) (Φ : P ⟶ M) (s : K ⟶ P.X), IsWeakEquivalence s ∧
      HomotopyClass.mk (s ≫ q.hom ≫ ev) = HomotopyClass.mk θ ∧
      HomotopyClass.mk (s ≫ Φ.hom) = HomotopyClass.mk κ := by
  replace h : ∀ c : SSet.π₀ K, ∃ (P : Mod SSet.{u} G) (q : P ⟶ F) (Φ : P ⟶ M)
      (s : (componentsSubcomplex K {c} : SSet.{u}) ⟶ P.X), IsWeakEquivalence s ∧
        HomotopyClass.mk (s ≫ q.hom ≫ ev) =
          HomotopyClass.mk ((componentsSubcomplex K {c}).ι ≫ θ) ∧
        HomotopyClass.mk (s ≫ Φ.hom) = HomotopyClass.mk ((componentsSubcomplex K {c}).ι ≫ κ) := by
    intro c
    obtain ⟨P, q, Φ, L, l, s, _, hc, hl, hs, h₁, h₂⟩ := h c
    rw [← hc]
    let P' := componentsMod hG P (Set.range (SSet.mapπ₀ s))
    have : SSet.KanComplex P'.X := kanComplex_componentsSubcomplex _
    obtain ⟨t, ht⟩ := (hl P'.X).2 (HomotopyClass.mk (toMetComponents s))
    obtain ⟨t, rfl⟩ := HomotopyClass.mk_surjective t
    rw [HomotopyClass.precomp_mk] at ht
    refine ⟨P', componentsMod.ι hG P _ ≫ q, componentsMod.ι hG P _ ≫ Φ, t,
      hl.of_comp_left (hs.of_homotopyClass_eq ht.symm), (hl Y).1 ?_, (hl M.X).1 ?_⟩
    · exact (HomotopyClass.mk_comp_congr_left ht ((componentsMod.ι hG P _).hom ≫ q.hom ≫ ev)).trans
        h₁
    · exact (HomotopyClass.mk_comp_congr_left ht ((componentsMod.ι hG P _).hom ≫ Φ.hom)).trans h₂
  choose P q Φ s hs h₁ h₂ using h
  have := isIso_sigmaDesc_components K
  let e := sigmaDesc fun c : SSet.π₀ K => (componentsSubcomplex K {c}).ι
  refine ⟨sigmaMod P, sigmaMod.desc q, sigmaMod.desc Φ, inv e ≫ sigmaMap s,
    (isWeakEquivalence_of_isIso _).comp (isWeakEquivalence_sigmaMap s hs), ?_, ?_⟩
  · have := HomotopyClass.mk_comp_congr_right (inv e) (sigma_mk_eq_of_forall
      (g := sigmaMap s ≫ (sigmaMod.desc q).hom ≫ ev) (g' := e ≫ θ) h₁)
    rwa [IsIso.inv_hom_id_assoc] at this
  · have := HomotopyClass.mk_comp_congr_right (inv e) (sigma_mk_eq_of_forall
      (g := sigmaMap s ≫ (sigmaMod.desc Φ).hom) (g' := e ≫ κ) h₂)
    rwa [IsIso.inv_hom_id_assoc] at this

/-- **Equivalent actions on path components.**  Let `A` be equivalent to `Y` and, as a space with an
action over `Y`, to `F`.  If a space `P` has equivariant maps to `F` and `M` and is equivalent to a
space `K` which is equivalent to unions of path components of `Y` and of `M`, all up to homotopy,
then `G` acts in the same way on the corresponding path components `U` of `A` and `B` of `M`. -/
theorem exists_areEquivalentOver_of_map {P : Mod SSet.{u} G} {a : A.X ⟶ Y} {ev : F.X ⟶ Y}
    (h : AreEquivalentOver ⟨F, ev⟩ ⟨A, a⟩) (ha : IsWeakEquivalence a)
    (hκ : IsWeakEquivalence (toMetComponents κ)) (hθ : IsWeakEquivalence (toMetComponents θ))
    (q : P ⟶ F) (Φ : P ⟶ M) {s : K ⟶ P.X} (hs : IsWeakEquivalence s)
    (h₁ : HomotopyClass.mk (s ≫ q.hom ≫ ev) = HomotopyClass.mk θ)
    (h₂ : HomotopyClass.mk (s ≫ Φ.hom) = HomotopyClass.mk κ) :
    ∃ (U B : Mod SSet.{u} G) (j : U ⟶ A) (b : B ⟶ M) (w : K ⟶ B.X) (t : B.X ⟶ Y),
      IsPathComponentInclusion j.hom ∧ IsPathComponentInclusion b.hom ∧ IsWeakEquivalence w ∧
      w ≫ b.hom = κ ∧ Nonempty (SSet.Homotopy (w ≫ t) θ) ∧
      AreEquivalentOver ⟨U, j.hom ≫ a⟩ ⟨B, t⟩ := by
  let S := Set.range (SSet.mapπ₀ θ)
  obtain ⟨t, ht⟩ := (hκ Y).2 (HomotopyClass.mk θ)
  obtain ⟨t, rfl⟩ := HomotopyClass.mk_surjective t
  rw [HomotopyClass.precomp_mk] at ht
  let Φ' := componentsMod.lift hG Φ (range_le_of_mk_eq hs h₂)
  have hΦ : HomotopyClass.mk (s ≫ Φ'.hom) = HomotopyClass.mk (toMetComponents κ) :=
    (isComponentwiseMono_componentsSubcomplex _).mk_eq_of_comp h₂
  have hΦ' : IsEquivariantWeakEquivalence Φ' := hs.of_comp_left (hκ.of_homotopyClass_eq hΦ.symm)
  let q' := componentsMod.lift hG q (S := SSet.mapπ₀ ev ⁻¹' S) (by
    rintro L - ⟨p, rfl⟩ i
    have := range_le_of_mk_eq hs h₁ L ⟨p, rfl⟩ i
    rw [Set.mem_preimage, SSet.mapπ₀_mk]
    exact (congrArg (fun v => SSet.π₀.mk v ∈ S) (NatTrans.naturality_apply ev _ _)).mpr this)
  have hev : IsWeakEquivalence (componentsMap ev (SSet.mapπ₀ ev ⁻¹' S) S fun _ h => h) :=
    isWeakEquivalence_componentsMap (h.isWeakEquivalence_iff.2 ha) _ _ fun _ => Iff.rfl
  have hq : HomotopyClass.mk (s ≫ q'.hom ≫ componentsMap ev (SSet.mapπ₀ ev ⁻¹' S) S fun _ h => h) =
      HomotopyClass.mk (toMetComponents θ) :=
    (isComponentwiseMono_componentsSubcomplex _).mk_eq_of_comp h₁
  have hq' : IsEquivariantWeakEquivalence q' :=
    hev.of_comp_right (hs.of_comp_left (hθ.of_homotopyClass_eq hq.symm))
  have e : HomotopyClass.mk (q.hom ≫ ev) = HomotopyClass.mk (Φ'.hom ≫ t) := by
    refine (hs Y).1 ?_
    rw [HomotopyClass.precomp_mk, HomotopyClass.precomp_mk, h₁, ← ht]
    exact (HomotopyClass.mk_comp_congr_left hΦ t).symm
  refine ⟨_, _, componentsMod.ι hG A (SSet.mapπ₀ a ⁻¹' S), componentsMod.ι hG M _,
    toMetComponents κ, t, isPathComponentInclusion_ι hG _ _, isPathComponentInclusion_ι hG _ _, hκ,
    rfl, nonempty_homotopy_of_mk_eq ht, ?_⟩
  refine .trans _ _ _ ((h.componentsOver hG S).symm _ _) ?_
  refine .trans _ ⟨P, q.hom ≫ ev⟩ _ (.symm _ _ (.rel _ _ ⟨q', hq', rfl⟩)) ?_
  exact .trans _ _ _ (areEquivalentOver_of_mk_eq P e) (.rel _ _ ⟨Φ', hΦ', rfl⟩)

end CobordismLurie
