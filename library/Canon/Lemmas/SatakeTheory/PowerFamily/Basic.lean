import Canon.Lemmas.InfinityCat.Operators.PointwiseFibre
import Canon.Lemmas.InfinityCat.RelativeCones
import Canon.Lemmas.InfinityCat.Straightening.Edges

/-!
# Families of functors

For a coCartesian fibration `p : X ⟶ S` and a simplicial set `L`, the maps from `L` to the fibres
of `p` form a coCartesian fibration over `S`, and an edge of it is coCartesian exactly when its
values at the vertices of `L` are (Lurie, *Higher topos theory*, Proposition 3.1.2.1).

## Main results

* `SatakeTheory.isCoCartesianFibration_power`
* `SatakeTheory.isCoCartesianEdge_iff_powerValue`
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat

noncomputable section

namespace SatakeTheory

variable {X Y S S' T : SSet.{u}}

/-- A map of coCartesian fibrations that carries some coCartesian edge to a coCartesian edge does
so for every coCartesian edge with the same source and image. -/
theorem isCoCartesianEdge_app_of_same_source {p : X ⟶ S} {q : Y ⟶ S'} {F : X ⟶ Y} {b : S ⟶ S'}
    (hF : F ≫ q = p ≫ b) (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration q)
    {e w : X _⦋1⦌} (he : IsCoCartesianEdge p e) (hw : IsCoCartesianEdge p w)
    (hs : X.δ 1 e = X.δ 1 w) (hbase : p.app _ w = p.app _ e)
    (hFw : IsCoCartesianEdge q (F.app _ w)) : IsCoCartesianEdge q (F.app _ e) := by
  have := hp.1
  obtain ⟨σ, h₂, h₁, hσ⟩ := hw.exists_two_simplex e hs (S.σ 1 (p.app _ w))
    (δ_comp_σ_succ_apply 1 _) ((δ_comp_σ_self_apply 1 _).trans hbase)
  have hc : IsCoCartesianEdge p (X.δ 0 σ) :=
    Straightening.isCoCartesianEdge_second hp σ (h₂.symm ▸ hw) (h₁.symm ▸ he)
  have hdeg : p.app _ (X.δ 0 σ) = S.σ 0 (S.δ 0 (p.app _ w)) := by
    rw [δ_naturality_apply, hσ]
    exact δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) le_rfl _
  obtain ⟨I⟩ := hc.invStruct_of_degenerate hdeg
  have hF₀ : IsCoCartesianEdge q (F.app _ (X.δ 0 σ)) := by
    refine Straightening.isCoCartesianEdge_of_vertical_invertible hq
      ((Edge.mk' (X.δ 0 σ)).map F)
      ⟨(I.map F).inv, (I.map F).inv, ⟨(I.map F).homInvId⟩, ⟨(I.map F).invHomId⟩⟩
      (s := b.app _ (S.δ 0 (p.app _ w))) ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hF _) (X.δ 0 σ)).trans ?_
    exact (congrArg (b.app _) hdeg).trans (σ_naturality_apply b 0 _)
  have h := Straightening.isCoCartesianEdge_long hq (F.app _ σ)
    (by rwa [← δ_naturality_apply, h₂]) (by rwa [← δ_naturality_apply])
  rwa [← δ_naturality_apply, h₁] at h

variable (p : X ⟶ S) (L : SSet.{u})

/-- The functors from `L` to the fibres of `p`, as a family over the base. -/
abbrev powerProj : relativeDiagrams p L ⟶ S :=
  pullback.snd _ _

variable {L}

/-- The value of the functors at a vertex. -/
def powerValue (l : L _⦋0⦌) : relativeDiagrams p L ⟶ X :=
  lift (SSet.const l) (𝟙 _) ≫ relativeDiagrams.diagram (𝟙 _)

/-- The values lie over the base. -/
theorem powerValue_comp (l : L _⦋0⦌) : powerValue p l ≫ p = powerProj p L := by
  rw [powerValue, Category.assoc, relativeDiagrams.diagram_comp, lift_snd_assoc,
    relativeDiagrams.base, Category.id_comp, Category.id_comp]

variable {p}

/-- The square that defines the family of functors. -/
theorem isPullback_power : IsPullback (pullback.fst ((ihom L).map p) _) (powerProj p L)
    ((ihom L).map p) (MonoidalClosed.curry (snd L S)) :=
  IsPullback.of_hasPullback _ _

variable [Quasicategory S]

/-- **The functors to the fibres of a coCartesian fibration form one.** -/
theorem isCoCartesianFibration_power (hp : IsCoCartesianFibration p) :
    IsCoCartesianFibration (powerProj p L) :=
  (hp.ihom_map L).of_isPullback isPullback_power

omit [Quasicategory S] in
/-- The value of an edge of functors, read in the simplicial set of all functors. -/
theorem powerValue_app (l : L _⦋0⦌) (w : (relativeDiagrams p L) _⦋1⦌) :
    (powerValue p l).app _ w =
      ((ihom.ev L).app X).app _ (L.σ 0 l, (pullback.fst ((ihom L).map p) _).app _ w) := by
  rw [powerValue, relativeDiagrams.diagram, MonoidalClosed.uncurry_eq, Category.id_comp]
  exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => ((ihom.ev L).app X).app (op ⦋1⦌)
    (L.map r.op l, (pullback.fst ((ihom L).map p) _).app _ w)) (Subsingleton.elim _ _)

/-- An edge of functors with coCartesian values is coCartesian. -/
theorem isCoCartesianEdge_power (hp : InnerFibration p) (w : (relativeDiagrams p L) _⦋1⦌)
    (hw : ∀ l, IsCoCartesianEdge p ((powerValue p l).app _ w)) :
    IsCoCartesianEdge (powerProj p L) w :=
  (isCoCartesianEdge_ihom_map hp _ fun l => powerValue_app l w ▸ hw l).of_isPullback
    isPullback_power

omit [Quasicategory S] in
/-- Every edge of the base has a lift with coCartesian values. -/
theorem exists_power_lift (hp : IsCoCartesianFibration p) (x : (relativeDiagrams p L) _⦋0⦌)
    (f : S _⦋1⦌) (hf : S.δ 1 f = (powerProj p L).app _ x) :
    ∃ w : (relativeDiagrams p L) _⦋1⦌, (relativeDiagrams p L).δ 1 w = x ∧
      (powerProj p L).app _ w = f ∧ ∀ l, IsCoCartesianEdge p ((powerValue p l).app _ w) := by
  have hsq := isPullback_power (p := p) (L := L)
  obtain ⟨e, he₁, he₂, he₃⟩ := hp.exists_ihom_lift L ((pullback.fst ((ihom L).map p) _).app _ x)
    ((MonoidalClosed.curry (snd L S)).app _ f)
    (by rw [← δ_naturality_apply, hf]; exact (congrArg (fun φ => φ.app _ x) hsq.w).symm)
  obtain ⟨w, hfst, hsnd⟩ := exists_app_of_isPullback hsq e f he₂
  refine ⟨w, app_ext_of_isPullback hsq ?_ ?_, hsnd, fun l => ?_⟩
  · exact (δ_naturality_apply _ 1 w).trans ((congrArg _ hfst).trans he₁)
  · exact (δ_naturality_apply _ 1 w).trans ((congrArg _ hsnd).trans hf)
  · rw [powerValue_app, hfst]
    exact he₃ l

/-- **CoCartesian edges of functors are those with coCartesian values.** -/
theorem isCoCartesianEdge_iff_powerValue (hp : IsCoCartesianFibration p)
    (w : (relativeDiagrams p L) _⦋1⦌) : IsCoCartesianEdge (powerProj p L) w ↔
      ∀ l : L _⦋0⦌, IsCoCartesianEdge p ((powerValue p l).app _ w) := by
  refine ⟨fun he l => ?_, isCoCartesianEdge_power hp.1 _⟩
  obtain ⟨v, hv₁, hv₂, hv⟩ := exists_power_lift hp ((relativeDiagrams p L).δ 1 w)
    ((powerProj p L).app _ w) (δ_naturality_apply _ 1 _).symm
  exact isCoCartesianEdge_app_of_same_source (b := 𝟙 S)
    ((powerValue_comp p l).trans (Category.comp_id _).symm) (isCoCartesianFibration_power hp) hp he
    (isCoCartesianEdge_power hp.1 _ hv) hv₁.symm hv₂ (hv l)

/-- An edge of a family of functors is coCartesian when its values are. -/
theorem isCoCartesianEdge_power_iff (hp : IsCoCartesianFibration p) (d : T ⟶ relativeDiagrams p L)
    (e : T _⦋1⦌) : IsCoCartesianEdge (powerProj p L) (d.app _ e) ↔
      ∀ l : L _⦋0⦌, IsCoCartesianEdge p ((relativeDiagrams.diagram d).app _ (L.σ 0 l, e)) := by
  have hd : ∀ l : L _⦋0⦌, (relativeDiagrams.diagram d).app _ (L.σ 0 l, e) =
      (powerValue p l).app _ (d.app _ e) := fun l => by
    rw [← Category.comp_id d, relativeDiagrams.diagram_natural, Category.comp_id]
    exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => (relativeDiagrams.diagram (𝟙 (relativeDiagrams p L))).app
      (op ⦋1⦌) (L.map r.op l, d.app (op ⦋1⦌) e)) (Subsingleton.elim _ _)
  simp only [hd, isCoCartesianEdge_iff_powerValue hp]

end SatakeTheory

end
