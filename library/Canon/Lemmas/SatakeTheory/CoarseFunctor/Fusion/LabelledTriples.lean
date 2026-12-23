import Canon.Lemmas.LanglandsSpectral.HK.Family.RepresentationTriples
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.LabelledOperations

/-!
# Triples over the tuples at labels

A point of a power of the curve gives a tuple at an operation with labels.  A triple of an arrow
out of this tuple and of an incidence at its end gives an arrow of the power, with the same
algebras, and an incidence at its end, with the same point of the curve: the tuple at the end has
fewer entries.

## Main results

* `SatakeTheory.CoarseFunctor.LabelledOperation.isDiscreteLeftFibration_tuples`
* `SatakeTheory.CoarseFunctor.LabelledOperation.exists_powerTriples`, unique by
  `SatakeTheory.CoarseFunctor.LabelledOperation.powerTriples_hom_ext`
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsStatement AlgebraicGeometry SSet.ArrowRetraction
open LanglandsTheory.RanTuples (Labels powerIncidenceSection powerSection powerTupleFunctor
  wholeOperation isPullback_powerIncidenceSection powerIncidenceSection_comm
  powerSection_toAlgebras)
open LanglandsSpectral (Triples tripleAlgebras incidencePoints)

noncomputable section

/-- A homotopy out of the image of a map lifts along a discrete left fibration. -/
theorem InfinityCat.IsDiscreteLeftFibration.exists_homotopy_lift {M E S : SSet.{u}} {p : E ⟶ S}
    (hp : IsDiscreteLeftFibration p) (x : M ⟶ E) (g : M ⊗ Δ[1] ⟶ S) (h : x ≫ p = ι₀ ≫ g) :
    ∃ H : M ⊗ Δ[1] ⟶ E, ι₀ ≫ H = x ∧ H ≫ p = g := by
  have h' : x ≫ p = toArrows g ≫ source _ := by rw [h, comp_source, toHomotopy_toArrows]
  refine ⟨toHomotopy (pullback.lift x (toArrows g) h' ≫ hp.arrowsLift), ?_, ?_⟩
  · exact (comp_source _).symm.trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hp.arrowsLift_source).trans (pullback.lift_fst _ _ _)))
  · refine Eq.trans ?_ (toHomotopy_toArrows g)
    rw [toHomotopy, Category.assoc, ← MonoidalClosed.uncurry_natural_right, Category.assoc,
      hp.arrowsLift_map, pullback.lift_snd]
    rfl

namespace SatakeTheory.CoarseFunctor.LabelledOperation

variable {n : ℕ}

/-- Parts of an operation over the same map are equal. -/
theorem eq_of_hom {a b b' : LabelledOperation.{u} n} (g : a ⟶ b) (g' : a ⟶ b')
    (h : b.operation = b'.operation) (hg : g.1 ≫ eqToHom h = g'.1) : b = b' := by
  obtain ⟨ρ, l, c⟩ := b
  obtain ⟨ρ', l', c'⟩ := b'
  obtain rfl : ρ = ρ' := h
  have hl : l = l' := funext fun i => (g.2 i).symm.trans ((congrArg (fun f => a.label
    (FactorisationOperation.labelMap f i)) ((Category.comp_id _).symm.trans hg)).trans (g'.2 i))
  subst hl
  rfl

/-- **Parts of an operation with labels have labels**, in one way. -/
theorem isDiscreteLeftFibration_forget (n : ℕ) :
    IsDiscreteLeftFibration (nerveMap (forget.{u} n)) := by
  intro d τ x hx
  change ComposableArrows FactorisationOperation.{u + 1} d at τ
  obtain ⟨⟨ρ, l, c⟩, rfl⟩ := nerveEquiv.symm.surjective x
  obtain rfl : ρ = τ.obj 0 := congrArg (fun z : ComposableArrows _ 0 => z.obj 0) hx
  let f (i : Fin (d + 1)) : τ.obj 0 ⟶ τ.obj i := τ.map (homOfLE (Fin.zero_le i))
  let σ : ComposableArrows (LabelledOperation.{u} n) d :=
    { obj := fun i => ⟨τ.obj i, fun j => l (FactorisationOperation.labelMap (f i) j),
        fun j j' => (f i).post.reflects _ _ (f i).map_root j j' (c _ _)⟩
      map := fun {i j} g => ⟨τ.map g, fun q => congrArg l
        ((FactorisationOperad.Hom.comp_label (τ.map g).post (f i).post (τ.map g).map_root
          (f i).map_root q).symm.trans (congrArg (fun h => FactorisationOperation.labelMap h q)
            (τ.map_comp (homOfLE (Fin.zero_le i)) g).symm))⟩
      map_id := fun _ => Subtype.ext (τ.map_id _)
      map_comp := fun _ _ => Subtype.ext (τ.map_comp _ _) }
  let g (i : Fin (d + 1)) : (⟨τ.obj 0, l, c⟩ : LabelledOperation.{u} n) ⟶ σ.obj i :=
    ⟨f i, fun _ => rfl⟩
  refine ⟨σ, ⟨rfl, ComposableArrows.ext₀ ?_⟩, ?_⟩
  · exact eq_of_hom (g 0) (𝟙 _) rfl ((Category.comp_id _).trans (τ.map_id 0))
  · rintro (s : ComposableArrows (LabelledOperation.{u} n) d) ⟨hs, hs₀⟩
    change s ⋙ forget n = τ at hs
    have h₀ : s.obj 0 = ⟨τ.obj 0, l, c⟩ := congrArg (fun z : ComposableArrows _ 0 => z.obj 0) hs₀
    refine CategoryTheory.Functor.ext (fun i => eq_of_hom
      (eqToHom h₀.symm ≫ s.map (homOfLE (Fin.zero_le i))) (g i) (Functor.congr_obj hs i) ?_)
      fun i j g => Subtype.ext ?_
    · have e := Functor.congr_hom hs (homOfLE (Fin.zero_le i))
      change (forget n).map (eqToHom h₀.symm ≫ s.map _) ≫ eqToHom _ = τ.map _
      rw [Functor.comp_map] at e
      simp only [Functor.map_comp, eqToHom_map, e, eqToHom_trans_assoc, Category.assoc,
        eqToHom_trans, eqToHom_refl, Category.comp_id]
      exact Category.id_comp _
    · have e := Functor.congr_hom hs g
      rw [Functor.comp_map] at e
      change (forget n).map (s.map g) = (forget n).map (eqToHom _ ≫ σ.map g ≫ eqToHom _)
      simp only [Functor.map_comp, eqToHom_map]
      exact e

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {K M : SSet.{u + 1}}

variable (n X) in
/-- The tuples at the labels lift in one way from the first vertex. -/
theorem isDiscreteLeftFibration_tuples : IsDiscreteLeftFibration (tuples n X) := by
  refine (LanglandsSpectral.isDiscreteLeftFibration_operationTuples X).of_comp ?_
  rw [tuples_hom]
  have hT : IsDiscreteLeftFibration (tuplesDeRham X (Labels n)).proj :=
    isDiscreteLeftFibration_nerveElements _ _
  intro d t x hx
  obtain ⟨a, ⟨ha, ha₀⟩, hua⟩ := isDiscreteLeftFibration_forget n d t.1 x.1 (congrArg Prod.fst hx)
  obtain ⟨b, ⟨hb, hb₀⟩, hub⟩ := hT d t.2 x.2 (congrArg Prod.snd hx)
  exact ⟨(a, b), ⟨Prod.ext ha hb, Prod.ext ha₀ hb₀⟩, fun y hy => Prod.ext
    (hua _ ⟨congrArg Prod.fst hy.1, congrArg Prod.fst hy.2⟩)
    (hub _ ⟨congrArg Prod.snd hy.1, congrArg Prod.snd hy.2⟩)⟩

/-- A point in the graphs of the tuple at some labels is in the graphs of the tuple. -/
theorem exists_incidence_whole
    (p : LabelledOperation.{u} n × (tupleFunctor X (Labels.{u} n)).Elements)
    {e : (operationPairFunctor X).Elements} (he : operationIncidenceProperty X e)
    (h : (NatTrans.mapElements (operationPairTuple X)).obj e = (tupleAt n X).obj p) :
    ∃ e' : (operationPairFunctor X).Elements, operationIncidenceProperty X e' ∧
      (NatTrans.mapElements (operationPairTuple X)).obj e' = (powerTupleFunctor X n).obj p.2 ∧
      (LanglandsSpectral.pairPointFunctor X).obj e' =
        (LanglandsSpectral.pairPointFunctor X).obj e := by
  obtain ⟨⟨ρ, A⟩, ⟨x, z⟩⟩ := e
  obtain rfl : ρ = p.1.operation := congrArg (fun e => e.1.1) h
  obtain rfl : A = p.2.1 := congrArg (fun e => e.1.2) h
  obtain rfl : x = ((tupleAt n X).obj p).2.down :=
    congrArg ULift.down (eq_of_heq (Sigma.mk.inj h).2)
  refine ⟨⟨(wholeOperation n, p.2.1), ⟨(((powerTupleFunctor X n).obj p.2).2.down, z)⟩⟩,
    ⟨rfl, fun t => ?_⟩, rfl, rfl⟩
  obtain ⟨i, hi⟩ := he.2 t
  exact ⟨p.1.label i, hi⟩

/-- The triples of a point, an arrow out of its tuple and an incidence at the end. -/
abbrev PowerTriples (σ : K ⟶ (tuplesDeRham X (Labels n)).points) : SSet.{u + 1} :=
  arrowTriples σ (incidenceDeRham X (Labels n)).hom

/-- Maps into these triples are determined by their points, their arrows of algebras and their
points of the curve. -/
theorem powerTriples_hom_ext {σ : K ⟶ (tuplesDeRham X (Labels n)).points}
    {a b : M ⟶ PowerTriples σ} (h₁ : a ≫ triplePoint σ _ = b ≫ triplePoint σ _)
    (h₂ : toHomotopy (a ≫ tripleArrow σ _) ≫ (tuplesDeRham X (Labels n)).proj =
      toHomotopy (b ≫ tripleArrow σ _) ≫ (tuplesDeRham X (Labels n)).proj)
    (h₃ : a ≫ tripleEnd σ _ ≫ powerIncidenceSection X n ≫ incidencePoints X =
      b ≫ tripleEnd σ _ ≫ powerIncidenceSection X n ≫ incidencePoints X) : a = b := by
  have hs (c : M ⟶ PowerTriples σ) :
      (c ≫ tripleArrow σ _) ≫ source _ = (c ≫ triplePoint σ _) ≫ σ :=
    (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) (triplePoint_comp σ _).symm).trans
      (Category.assoc _ _ _).symm)
  have ht (c : M ⟶ PowerTriples σ) : (c ≫ tripleEnd σ _) ≫ (incidenceDeRham X (Labels n)).hom =
      (c ≫ tripleArrow σ _) ≫ target _ :=
    (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) (tripleArrow_comp σ _).symm).trans
      (Category.assoc _ _ _).symm)
  have harrow : a ≫ tripleArrow σ _ = b ≫ tripleArrow σ (incidenceDeRham X (Labels n)).hom :=
    toHomotopy_injective (LanglandsSpectral.homotopy_ext_of_start
      (isDiscreteLeftFibration_nerveElements _ _) h₂ ((comp_source _).symm.trans
        ((hs a).trans ((congrArg (· ≫ σ) h₁).trans ((hs b).symm.trans (comp_source _))))))
  have hend := (ht a).trans ((congrArg (· ≫ target _) harrow).trans (ht b).symm)
  refine triples_ext h₁ harrow ((isPullback_powerIncidenceSection X n).hom_ext
    (LanglandsSpectral.incidence_hom_ext ?_ ?_) hend)
  · have he (c : M ⟶ PowerTriples σ) := (Category.assoc (c ≫ tripleEnd σ _) _ _).trans
      ((congrArg (_ ≫ ·) (powerIncidenceSection_comm X n)).trans (Category.assoc _ _ _).symm)
    exact (he a).trans ((congrArg (· ≫ _) hend).trans (he b).symm)
  · simpa only [Category.assoc] using h₃

/-- **Triples over the tuples at labels are triples over the power.** -/
theorem exists_powerTriples (l : K ⟶ nerve (LabelledOperation.{u} n))
    (σ : K ⟶ (tuplesDeRham X (Labels n)).points) {q : K ⟶ (operationTuples X).left}
    (hq : lift l σ ≫ tuples n X = q) :
    ∃ P : Triples q ⟶ PowerTriples σ, P ≫ triplePoint σ _ = triplePoint q _ ∧
      toHomotopy (P ≫ tripleArrow σ _) ≫ (tuplesDeRham X (Labels n)).proj = tripleAlgebras q ∧
      P ≫ tripleEnd σ _ ≫ powerIncidenceSection X n ≫ incidencePoints X =
        tripleEnd q _ ≫ incidencePoints X := by
  let x := triplePoint q (operationIncidence X).hom
  let w := tripleEnd q (operationIncidence X).hom
  obtain ⟨H, h₀, hH⟩ := (isDiscreteLeftFibration_tuples n X).exists_homotopy_lift (x ≫ lift l σ)
    (toHomotopy (tripleArrow q (operationIncidence X).hom)) (by
      rw [Category.assoc, hq, LanglandsSpectral.tripleArrow_start])
  have hn : tuples n X ≫ (operationTuples X).hom ≫ snd _ _ =
      snd _ _ ≫ (tuplesDeRham X (Labels n)).proj := by
    rw [← Category.assoc, tuples_hom, tensorHom_snd]
  have hw : w ≫ (operationIncidence X).hom = (ι₁ ≫ H) ≫ tuples n X := by
    rw [Category.assoc, hH]
    exact LanglandsSpectral.tripleEnd_hom q
  let c : (tuplesDeRham X (Labels n)).points ⟶ nerve (tupleFunctor X (Labels.{u} n)).Elements :=
    pullback.snd _ _
  have hc : powerSection X n ≫ LanglandsSpectral.tupleChains X =
      c ≫ nerveMap (powerTupleFunctor X n) := pullback.lift_snd _ _ _
  let t := (ι₁ ≫ H) ≫ snd _ _
  obtain ⟨ν, hν, hνz⟩ := LanglandsSpectral.exists_incidence_lift (t ≫ powerSection X n)
    (w ≫ incidencePoints X) (by
      refine (Category.assoc _ _ _).trans ((congrArg (w ≫ ·)
        (LanglandsSpectral.incidencePoints_π X)).trans ?_)
      rw [LanglandsSpectral.tupleChains_algebras, reassoc_of% hw, reassoc_of% hn]
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (t ≫ powerSection X n ≫ ·)
        (LanglandsSpectral.tupleChains_algebras X))).symm
      rw [reassoc_of% (powerSection_toAlgebras X n)]
      simp only [t, Category.assoc]) (fun m => by
      obtain ⟨e, he, heb, hez⟩ := LanglandsSpectral.exists_incidence_app w m
      obtain ⟨e', he', heb', hez'⟩ := exists_incidence_whole
        (nerveEquiv ((ι₁ ≫ H).app _ m).1, nerveEquiv (c.app _ ((ι₁ ≫ H).app _ m).2)) he
        (heb.trans ((congrArg (fun f : Triples q ⟶ _ => nerveEquiv
          ((f ≫ LanglandsSpectral.tupleChains X).app _ m)) hw).trans (congrArg
            (fun f : nerve (LabelledOperation.{u} n) ⊗ (tuplesDeRham X (Labels n)).points ⟶ _ =>
              nerveEquiv (f.app _ ((ι₁ ≫ H).app _ m))) (tuples_chains n X))))
      exact ⟨e', he', heb'.trans (congrArg (fun f : (tuplesDeRham X (Labels n)).points ⟶ _ =>
        nerveEquiv (f.app _ (t.app _ m))) hc).symm, hez'.trans hez⟩)
  have hr : x ≫ σ = toArrows (H ≫ snd _ _) ≫ source _ := by
    rw [comp_source, toHomotopy_toArrows, reassoc_of% h₀, lift_snd]
  have ht : toArrows (H ≫ snd _ _) ≫ target _ = t := by
    rw [comp_target, toHomotopy_toArrows]
    exact (Category.assoc _ _ _).symm
  have sq := isPullback_powerIncidenceSection X n
  refine ⟨triplesLift σ _ x (toArrows (H ≫ snd _ _)) (sq.lift ν t hν) hr
    (ht.trans (sq.lift_snd _ _ _).symm), triplesLift_point _ _ _ _ _ _ _, ?_, ?_⟩
  · rw [triplesLift_arrow, toHomotopy_toArrows, Category.assoc, ← hn, reassoc_of% hH]
  · exact (triplesLift_end_assoc _ _ _ _ _ _ _ _).trans ((sq.lift_fst_assoc _ _ _ _).trans hνz)

end SatakeTheory.CoarseFunctor.LabelledOperation
