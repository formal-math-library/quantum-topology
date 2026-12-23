import Canon.Lemmas.InfinityCat.CommutativeModules.SegalPartition
import Canon.Lemmas.InfinityCat.EquivalenceFactors
import Canon.Lemmas.Supplements.PresentableMorita.Duals.GeneratedLifts

/-!
# Partitions of families

The objects over a family are families of objects over the parts of a partition of its members.

## Main definitions and results

* `Supplements.IsPartition`
* `Supplements.isEquivalence_pi_of_isPartition`
* `Supplements.HasGeneratedLifts.isEquivalence_pi_of_isPartition`
-/

universe u

open CategoryTheory Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat Limits

noncomputable section

namespace Supplements

/-- The maps `g i` of pointed sets together decompose `{1, …, m}` into the sets `{1, …, n i}`. -/
structure IsPartition {m : ℕ} {ι : Type} {n : ι → ℕ}
    (g : ∀ i, FinPtd.of.{u} m ⟶ FinPtd.of (n i)) : Prop where
  existsUnique_source (z : Σ i, Fin (n i)) : ∃! x : Fin m, g z.1 x = some z.2
  existsUnique_target (x : Fin m) : ∃! z : Σ i, Fin (n i), g z.1 x = some z.2

/-- The members of a family correspond to those of the parts of a partition. -/
theorem IsPartition.exists_equiv {m : ℕ} {ι : Type} {n : ι → ℕ}
    {g : ∀ i, FinPtd.of.{u} m ⟶ FinPtd.of (n i)} (hg : IsPartition g) :
    ∃ e : (Σ i, Fin (n i)) ≃ Fin m, ∀ i k, g i (e ⟨i, k⟩) = some k := by
  choose e he he' using hg.existsUnique_source
  refine ⟨Equiv.ofBijective e ⟨fun z z' h => ?_, fun x => ?_⟩, fun i k => he ⟨i, k⟩⟩
  · exact (hg.existsUnique_target (e z)).unique (he z) (h ▸ he z')
  · obtain ⟨z, hz, -⟩ := hg.existsUnique_target x
    exact ⟨z, (he' z x hz).symm⟩

/-- The maps of a partition are inert. -/
theorem IsPartition.isInert {m : ℕ} {ι : Type} {n : ι → ℕ}
    {g : ∀ i, FinPtd.of.{u} m ⟶ FinPtd.of (n i)} (hg : IsPartition g) (i : ι) :
    FinPtd.IsInert (g i) :=
  fun k => hg.existsUnique_source ⟨i, k⟩

/-- If the functors out of each factor of a product are jointly an equivalence, then all of them are
jointly an equivalence. -/
theorem isEquivalence_pi_lift_sigma {ι : Type} {n : ι → ℕ} {Y : ι → SSet.{u}}
    {Z : (Σ i, Fin (n i)) → SSet.{u}} (U : ∀ z : Σ i, Fin (n i), Y z.1 ⟶ Z z)
    (hU : ∀ i, InfinityCat.IsEquivalence
      (Pi.lift fun k => U ⟨i, k⟩ : Y i ⟶ ∏ᶜ fun k : Fin (n i) => Z ⟨i, k⟩)) :
    InfinityCat.IsEquivalence (Pi.lift fun z => Pi.π Y z.1 ≫ U z) := by
  have h := isEquivalence_piMap _ hU
  have := h.2.1
  refine (congrArg InfinityCat.IsEquivalence (Pi.hom_ext _ _ fun z => ?_)).mp
    (h.comp (isEquivalence_of_isIso (piPiIso (fun i => Fin (n i)) fun i k => Z ⟨i, k⟩).hom))
  simp [piPiIso]

/-- If the objects over a family are the families of objects over its members, then they are also
the families of objects over the parts of a partition. -/
theorem isEquivalence_pi_of_isPartition {X V W : SSet.{u}} [Quasicategory V]
    {q : X ⟶ NFin.{u}} {f : X ⟶ V} {w : W ⟶ V} (hw : IsCoCartesianFibration w)
    (h : ∀ {n : ℕ} {x : X _⦋0⦌}, q.app _ x = NFin.pt n → ∀ {y : Fin n → X _⦋0⦌}
      (e : ∀ i, Edge x (y i)), (∀ i, IsCoCartesianEdge q (e i).edge) →
      (∀ i, q.app _ (e i).edge = (NFin.rho n i).edge) →
      ∀ T : ∀ i, (fibre w (f.app _ x) : SSet.{u}) ⟶ fibre w (f.app _ (y i)),
        (∀ i, IsAssociatedFunctor w ((e i).map f) (T i)) →
          InfinityCat.IsEquivalence (Limits.Pi.lift T))
    (hq : IsCoCartesianFibration q) {m : ℕ} {ι : Type} {n : ι → ℕ}
    {g : ∀ i, FinPtd.of.{u} m ⟶ FinPtd.of (n i)} (hg : IsPartition g) {x : X _⦋0⦌}
    (hx : q.app _ x = NFin.pt m) {y : ι → X _⦋0⦌} (e : ∀ i, Edge x (y i))
    (he : ∀ i, IsCoCartesianEdge q (e i).edge)
    (heg : ∀ i, q.app _ (e i).edge = (nerve.edgeMk (g i)).edge)
    (T : ∀ i, (fibre w (f.app _ x) : SSet.{u}) ⟶ fibre w (f.app _ (y i)))
    (hT : ∀ i, IsAssociatedFunctor w ((e i).map f) (T i)) :
    InfinityCat.IsEquivalence (Limits.Pi.lift T) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have := hq.1
  obtain ⟨ε, hε⟩ := hg.exists_equiv
  have hy (i) : q.app _ (y i) = NFin.pt (n i) :=
    ((e i).map q).tgt_eq.symm.trans ((congrArg (NFin.{u}.δ 0) (heg i)).trans
      (nerve.edgeMk (g i)).tgt_eq)
  choose d hd₁ hdq hd using fun z : Σ i, Fin (n i) => hq.2 (y z.1) (NFin.rho (n z.1) z.2).edge
    ((NFin.rho (n z.1) z.2).src_eq.trans (hy z.1).symm)
  choose t ht₂ ht₀ htq using fun z : Σ i, Fin (n i) => exists_triangle_over q (e z.1).edge (d z)
    ((e z.1).tgt_eq.trans (hd₁ z).symm)
    (ComposableArrows.mk₂ (g z.1) (FinPtd.rho (n z.1) z.2) : NFin.{u} _⦋2⦌)
    ((nerve.δ₂_mk₂_eq _ _).trans (heg z.1).symm) ((nerve.δ₀_mk₂_eq _ _).trans (hdq z).symm)
  let c (z : Σ i, Fin (n i)) : Edge x (X.δ 0 (d z)) := Edge.mk (X.δ 1 (t z))
    ((δ_comp_δ_self_apply (i := (1 : Fin 2)) (t z)).trans
      ((congrArg (X.δ 1) (ht₂ z)).trans (e z.1).src_eq))
    ((δ_comp_δ_self_apply (i := (0 : Fin 2)) (t z)).symm.trans (congrArg (X.δ 0) (ht₀ z)))
  have hc (z) : IsCoCartesianEdge q (c z).edge :=
    IsCoCartesianEdge.long_of_triangle hq.1 (t z) (ht₂ z ▸ he z.1) (ht₀ z ▸ hd z)
  have hcq (z : Σ i, Fin (n i)) : q.app _ (c z).edge = (NFin.rho m (ε z)).edge := by
    refine (δ_naturality_apply q 1 (t z)).trans ((congrArg (NFin.{u}.δ 1) (htq z)).trans
      ((nerve.δ₁_mk₂_eq _ _).trans (congrArg ComposableArrows.mk₁ ?_)))
    exact FinPtd.IsInert.comp_rho (K := PUnit) (α := fun _ => g z.1) (c := ⟨⟩) (hg.isInert z.1)
      (hε z.1 z.2)
  choose U hU using fun z : Σ i, Fin (n i) => IsAssociatedFunctor.exists_of_isCoCartesianFibration
    hw ((Edge.mk (d z) (hd₁ z) rfl : Edge (y z.1) (X.δ 0 (d z))).map f)
  choose G hG using fun z => IsAssociatedFunctor.exists_of_isCoCartesianFibration hw ((c z).map f)
  have hTG (z : Σ i, Fin (n i)) : AreNaturallyEquivalent (T z.1 ≫ U z) (G z) :=
    IsAssociatedFunctor.areNaturallyEquivalent_triangle hw (f := (e z.1).map f)
      (g := (Edge.mk (d z) (hd₁ z) rfl).map f) (h := (c z).map f) (f.app _ (t z))
      ((δ_naturality_apply f 2 (t z)).symm.trans (congrArg (f.app _) (ht₂ z)))
      ((δ_naturality_apply f 0 (t z)).symm.trans (congrArg (f.app _) (ht₀ z)))
      (δ_naturality_apply f 1 (t z)).symm (hT z.1) (hU z) (hG z)
  have hU' (i) := h (hy i) (fun k => Edge.mk (d ⟨i, k⟩) (hd₁ ⟨i, k⟩) rfl)
    (fun k => hd ⟨i, k⟩) (fun k => hdq ⟨i, k⟩) _ fun k => hU ⟨i, k⟩
  have hG' := h hx (fun j => c (ε.symm j)) (fun j => hc _)
    (fun j => (hcq _).trans (by rw [ε.apply_symm_apply])) _ fun j => hG (ε.symm j)
  let P (z : Σ i, Fin (n i)) : SSet.{u} := fibre w (f.app _ (X.δ 0 (d z)))
  have := hw.1
  have hP (z) : Quasicategory (P z) := inferInstance
  refine isEquivalence_of_factors hG' (isEquivalence_pi_lift_sigma (Z := P) U hU') ε
    (fun z => eqToHom (congrArg P (ε.symm_apply_apply z)))
    (fun z => isEquivalence_of_isIso _) fun z => ?_
  have key (z' : Σ i, Fin (n i)) (h : z' = z) : AreNaturallyEquivalent
      (Pi.lift T ≫ Pi.π _ z.1 ≫ U z) (G z' ≫ eqToHom (congrArg P h)) := by
    subst h
    rw [eqToHom_refl, Category.comp_id, Pi.lift_π_assoc]
    exact hTG z'
  exact key _ (ε.symm_apply_apply z)

/-- **The objects over a family are families of objects over the parts of a partition.** -/
theorem HasGeneratedLifts.isEquivalence_pi_of_isPartition {X V W : SSet.{u}} [Quasicategory V]
    {q : X ⟶ NFin.{u}} {f : X ⟶ V} {w : W ⟶ V} (h : HasGeneratedLifts q f w)
    (hq : IsCoCartesianFibration q) {m : ℕ} {ι : Type} {n : ι → ℕ}
    {g : ∀ i, FinPtd.of.{u} m ⟶ FinPtd.of (n i)} (hg : IsPartition g) {x : X _⦋0⦌}
    (hx : q.app _ x = NFin.pt m) {y : ι → X _⦋0⦌} (e : ∀ i, Edge x (y i))
    (he : ∀ i, IsCoCartesianEdge q (e i).edge)
    (heg : ∀ i, q.app _ (e i).edge = (nerve.edgeMk (g i)).edge)
    (T : ∀ i, (fibre w (f.app _ x) : SSet.{u}) ⟶ fibre w (f.app _ (y i)))
    (hT : ∀ i, IsAssociatedFunctor w ((e i).map f) (T i)) :
    InfinityCat.IsEquivalence (Limits.Pi.lift T) :=
  Supplements.isEquivalence_pi_of_isPartition h.isCoCartesianFibration h.isEquivalence_pi hq hg hx
    e he heg T hT

end Supplements

end
