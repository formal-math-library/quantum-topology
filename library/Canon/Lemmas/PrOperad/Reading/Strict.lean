/-
Data on a part of an operadic nerve with given values at some objects and morphisms.
-/
import Canon.Lemmas.InfinityCat.OperadicNerveInvariant
import Canon.Lemmas.PrOperad.Reading.Frames

/-!
# Data with given values

Data on a part of an operadic nerve have, up to natural equivalence over the pointed finite sets,
any given families that are equivalent to their values at some objects, and any given morphisms of
these that correspond to their values at some morphisms of objects.

## Main results

* `FactorizationHomology.Bridge.exists_strict`
-/

open CategoryTheory Simplicial Opposite InfinityCat

noncomputable section

/-- A family of elements of given types extends along an injection. -/
theorem Function.Injective.exists_forall_eq {ι I : Type*} {V : I → Type*} {e : ι → I}
    (he : Function.Injective e) (hV : ∀ i, Nonempty (V i)) (v : ∀ j, V (e j)) :
    ∃ s : ∀ i, V i, ∀ j, s (e j) = v j := by
  classical
  have d (i : I) : V i := (hV i).some
  have key (j j' : ι) (h : e j' = e j) : h ▸ v j' = v j := by
    obtain rfl := he h
    rfl
  refine ⟨fun i => if h : ∃ j, e j = i then h.choose_spec ▸ v h.choose else d i, fun j => ?_⟩
  have h : ∃ j', e j' = e j := ⟨j, rfl⟩
  exact (dif_pos h).trans (key j _ h.choose_spec)

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam CellMap

universe w

/-- Along an equivalence of the sources every morphism of families has a corresponding one. -/
theorem CellMap.exists_map {k : Type w} [CommRing k] {X Y X' Y' : PrOp.Fam.{w} k} {L : X ⟶ X'}
    (hL : IsEquiv L) (f : X ⟶ Y) (L' : Y ⟶ Y') :
    ∃ m : X' ⟶ Y', Nonempty (L ≫ m ⟶ f ≫ L') := by
  obtain ⟨M, ⟨c⟩, -⟩ := hL
  exact ⟨M ≫ f ≫ L', ⟨eqToHom (Category.assoc L M (f ≫ L')).symm ≫ whiskerRight c (f ≫ L') ≫
    eqToHom (Category.id_comp (f ≫ L'))⟩⟩

variable {C : Type (w + 2)} [Category.{w + 1} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type (w + 1)} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

/-- The edge of a morphism determines it with its source and target. -/
theorem edge_sigma_injective : Function.Injective
    fun f : Σ X Y : OperadicNerve.Fam U hC, X ⟶ Y => OperadicNerve.edge f.2.2 := fun _ _ h =>
  congrArg (fun F : ComposableArrows (OperadicNerve.Fam U hC) 1 =>
    (⟨F.obj 0, F.obj 1, F.map (homOfLE (Fin.zero_le (1 : Fin 2)))⟩ :
      Σ X Y : OperadicNerve.Fam U hC, X ⟶ Y))
    (CoherentNerve.ofNerve_app_injective (OperadicNerve.Fam U hC) (op ⦋1⦌) h)

variable {C' : Type (w + 2)} [Category.{w + 1} C'] [∀ X Y : C', TopologicalSpace (X ⟶ Y)]
  {P : NervePart U hC C'} {k : Type w} [CommRing k] {D : CellMap k (P.sub : SSet.{w + 2})}

/-- An identity morphism with an identity correspondence is an identity. -/
theorem Frame.Reading.mk_eq_id (F : Frame D) {m : F.fam ⟶ F.fam}
    {c : F.lift ≫ m ⟶ readHom D (𝟙 F.pt.1) ≫ F.lift} (hm : m = 𝟙 _) (hc : ∃ h, c = eqToHom h) :
    (⟨𝟙 F.pt.1, m, c⟩ : F ⟶ F) = 𝟙 F := by
  subst hm
  obtain ⟨_, rfl⟩ := hc
  rfl

/-- On a part given by a faithful functor, injective on objects, the morphism of families of a
morphism determines it with its source and target. -/
theorem toFam_sigma_injective [P.toFam.Faithful] (hP : Function.Injective P.toFam.obj) :
    Function.Injective fun f : Σ X Y : C', X ⟶ Y =>
      (⟨_, _, P.toFam.map f.2.2⟩ : Σ X Y : OperadicNerve.Fam U hC, X ⟶ Y) := by
  rintro ⟨X, Y, f⟩ ⟨X', Y', f'⟩ h
  obtain rfl := hP (congrArg Sigma.fst h)
  obtain rfl := hP (congrArg (fun x => x.2.1) h)
  obtain rfl := P.toFam.map_injective (eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2)
  rfl

/-- **Data with given values.** Given families `F i` equivalent to the values of the data `D` at
different objects, with the same indices, and morphisms `r j` of these families that correspond to
the values of `D` at different morphisms, none of them an identity, there is a map `𝔹` naturally
equivalent to that of `D` over the pointed finite sets with exactly these values. Its isomorphisms
of paths are those of the readings `m f` of the morphisms `f`. The part on which the data are given
has the objects and morphisms of a subcategory. -/
theorem exists_strict [P.toFam.Faithful] (hP : Function.Injective P.toFam.obj) {ι κ : Type}
    (F : ι → Frame D) (hF : Function.Injective fun i => (F i).pt)
    (hF' : ∀ i, ∃ e, (PrOp.Fam.indexFunctor k).map (F i).lift = eqToHom e) (src tgt : κ → ι)
    (r : ∀ j, F (src j) ⟶ F (tgt j))
    (hr : Function.Injective fun j => (⟨(F (src j)).pt.1, (F (tgt j)).pt.1, (r j).hom⟩ :
      Σ X Y : C', X ⟶ Y))
    (hr' : ∀ j X, (⟨(F (src j)).pt.1, (F (tgt j)).pt.1, (r j).hom⟩ : Σ X Y : C', X ⟶ Y) ≠
      ⟨X, X, 𝟙 X⟩) :
    ∃ (𝔹 : (P.sub : SSet.{w + 2}) ⟶ PrOp.{w} k)
      (m : ∀ {i i' : ι} (_ : (F i).pt.1 ⟶ (F i').pt.1), (F i).fam ⟶ (F i').fam)
      (c : ∀ {i i' : ι} (f : (F i).pt.1 ⟶ (F i').pt.1),
        (F i).lift ≫ m f ⟶ readHom D f ≫ (F i').lift),
      AreNaturallyEquivalentOver (PrOp.proj k) D.toHom 𝔹 ∧
      (∀ j, (⟨(r j).hom, m (r j).hom, c (r j).hom⟩ : F (src j) ⟶ F (tgt j)) = r j) ∧
      (∀ i, (⟨𝟙 (F i).pt.1, m (𝟙 _), c (𝟙 _)⟩ : F i ⟶ F i) = 𝟙 (F i)) ∧
      (∀ {i i' : ι} (f : (F i).pt.1 ⟶ (F i').pt.1),
        𝔹.app (op ⦋1⦌) (partEdge f).edge = PrOp.edge (m f)) ∧
      ∀ {i i' i'' : ι} (f : (F i).pt.1 ⟶ (F i').pt.1) (g : (F i').pt.1 ⟶ (F i'').pt.1)
        (e : (F i).pt.1 ⟶ (F i'').pt.1) (γ : Path e (f ≫ g)),
        𝔹.app (op ⦋2⦌) (partTriangle f g γ).simplex =
          PrOp.triangle (m f) (m g) (Frame.cell (⟨e, m e, c e⟩ : F i ⟶ F i'')
            ((⟨f, m f, c f⟩ : F i ⟶ F i') ≫ (⟨g, m g, c g⟩ : F i' ⟶ F i'')) γ) := by
  let V (a : (P.sub : SSet.{w + 2}) _⦋0⦌) : Type _ :=
    {p : Σ' fam : PrOp.Fam.{w} k, D.obj a ⟶ fam //
      IsEquiv p.2 ∧ ∃ e, (PrOp.Fam.indexFunctor k).map p.2 = eqToHom e}
  obtain ⟨s, hs⟩ := Function.Injective.exists_forall_eq (V := V)
    (e := fun i => partVertex (F i).pt)
    (fun i i' h => hF (Subtype.ext (hP (OperadicNerve.vertex_injective
      (congrArg Subtype.val h)))))
    (fun a => ⟨⟨⟨D.obj a, 𝟙 _⟩, isEquiv_id _, rfl, CategoryTheory.Functor.map_id _ _⟩⟩)
    fun i => ⟨⟨(F i).fam, (F i).lift⟩, (F i).isEquiv, hF' i⟩
  let G (X : {X : C' // P.mem X}) : Frame D :=
    ⟨X, (s (partVertex X)).1.1, (s (partVertex X)).1.2, (s (partVertex X)).2.1⟩
  obtain ⟨p, rfl⟩ : ∃ p, F = fun i => G (p i) :=
    ⟨fun i => (F i).pt, funext fun i => (congrArg (fun q : V _ =>
      (⟨(F i).pt, q.1.1, q.1.2, q.2.1⟩ : Frame D)) (hs i)).symm⟩
  clear hs
  let W (x : Σ a b : (P.sub : SSet.{w + 2}) _⦋0⦌, SSet.Edge a b) : Type _ :=
    Σ' m : (s x.1).1.1 ⟶ (s x.2.1).1.1, (s x.1).1.2 ≫ m ⟶ D.map x.2.2 ≫ (s x.2.1).1.2
  have hid (a) : (s a).1.2 ≫ 𝟙 _ = D.map (SSet.Edge.id a) ≫ (s a).1.2 := by
    rw [D.map_id, Category.id_comp, Category.comp_id]
  let E : κ ⊕ (P.sub : SSet.{w + 2}) _⦋0⦌ → Σ a b : (P.sub : SSet.{w + 2}) _⦋0⦌, SSet.Edge a b :=
    Sum.elim (fun j => ⟨partVertex (p (src j)), partVertex (p (tgt j)), partEdge (r j).hom⟩)
      fun a => ⟨a, a, SSet.Edge.id a⟩
  have hE' (j) (a : (P.sub : SSet.{w + 2}) _⦋0⦌) : E (.inl j) ≠ E (.inr a) := fun h => by
    have h' : (⟨_, _, P.toFam.map (r j).hom⟩ : Σ X Y : OperadicNerve.Fam U hC, X ⟶ Y) =
        ⟨OperadicNerve.family a.1, OperadicNerve.family a.1, 𝟙 _⟩ :=
      edge_sigma_injective ((congrArg (fun x => x.2.2.edge.1) h).trans
        ((congrArg ((OperadicNerve U hC).σ 0) (OperadicNerve.vertex_family a.1).symm).trans
          (edge_id _).symm))
    exact hr' j (p (src j)).1 (toFam_sigma_injective hP (h'.trans
      ((congrArg (fun Z => (⟨Z, Z, 𝟙 Z⟩ : Σ X Y : OperadicNerve.Fam U hC, X ⟶ Y))
        (congrArg Sigma.fst h').symm).trans
          (congrArg (fun f => (⟨_, _, f⟩ : Σ X Y : OperadicNerve.Fam U hC, X ⟶ Y))
            (P.toFam.map_id _).symm))))
  have hE : Function.Injective E := by
    rintro (j | a) (j' | a') h
    · exact congrArg _ (hr (toFam_sigma_injective hP
        (edge_sigma_injective (congrArg (fun x => x.2.2.edge.1) h))))
    · exact absurd h (hE' j a')
    · exact absurd h.symm (hE' j' a)
    · exact congrArg _ (congrArg Sigma.fst h)
  have hW (x) : Nonempty (W x) := by
    obtain ⟨m, ⟨c⟩⟩ := CellMap.exists_map (s x.1).2.1 (D.map x.2.2) (s x.2.1).1.2
    exact ⟨⟨m, c⟩⟩
  obtain ⟨t, ht⟩ := hE.exists_forall_eq hW
    (Sum.rec (fun j => ⟨(r j).read, (r j).iso⟩) fun a => ⟨𝟙 _, eqToHom (hid a)⟩)
  let T : D.Transport :=
    { fam a := (s a).1.1
      lift a := (s a).1.2
      isEquiv a := (s a).2.1
      map e := (t ⟨_, _, e⟩).1
      iso e := (t ⟨_, _, e⟩).2
      map_id a := congrArg PSigma.fst (ht (.inr a))
      iso_id a := by
        have key (q : W (E (.inr a))) (h : q = ⟨𝟙 _, eqToHom (hid a)⟩) :
            ∃ h, q.2 = eqToHom h := by
          subst h
          exact ⟨hid a, rfl⟩
        exact key _ (ht (.inr a)) }
  have hT : T.IsOver := fun a => (s a).2.2
  refine ⟨T.toCellMap.toHom, fun f => T.map (partEdge f), fun f => T.iso (partEdge f),
    hT.areNaturallyEquivalentOver, fun j => ?_, fun i => ?_, fun f => T.toCellMap.toHom_app_edge _,
    fun f g e γ => (T.toCellMap.toHom_app_triangle _).trans (congrArg (PrOp.triangle _ _) ?_)⟩
  · exact congrArg (fun q : W (E (.inl j)) => (⟨(r j).hom, q.1, q.2⟩ : Frame.Reading _ _))
      (ht (.inl j))
  · have e : partEdge (𝟙 (p i).1) = SSet.Edge.id (partVertex (p i)) :=
      SSet.Edge.ext (Subtype.ext ((congrArg OperadicNerve.edge (P.toFam.map_id _)).trans
        (edge_id _)))
    have h₁ : T.map (partEdge (𝟙 (p i).1)) = 𝟙 _ := e ▸ T.map_id _
    have h₂ : ∃ h, T.iso (partEdge (𝟙 (p i).1)) = eqToHom h := e ▸ T.iso_id _
    exact Frame.Reading.mk_eq_id (G (p i)) h₁ h₂
  · exact (isSquareCell_squareCell _ _ _ _ (T.isEquiv _)).unique (T.isEquiv _)
      (Frame.isSquareCell_cell (F := G (p _)) (G := G (p _)) (H := G (p _)) ⟨f, _, _⟩ ⟨g, _, _⟩
        ⟨e, _, _⟩ γ)

end FactorizationHomology.Bridge

end
