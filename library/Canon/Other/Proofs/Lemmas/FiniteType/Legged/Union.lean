import Canon.Other.Proofs.Lemmas.FiniteType.Legged.Insertion
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Disjoint union on classes of legged graphs

The disjoint union of legged graphs respects AS and IHX in each factor, so it is bilinear on
classes; up to the names of the legs it is commutative, associative and has the empty graph as
unit.
-/

namespace Canon.FiniteType.LeggedGraph

variable {V W U V' W' A B C A' B' : Type}

/-- Renaming ports in the factors renames them in the union. -/
theorem union_map (P : LeggedGraph V A) (Q : LeggedGraph W B) (e : V × Fin 3 ≃ V' × Fin 3)
    (f : W × Fin 3 ≃ W' × Fin 3) (π : A ≃ A') (ρ : B ≃ B') :
    (P.map (e.sumCongr π)).union (Q.map (f.sumCongr ρ)) =
      (P.union Q).map ((sumPorts e f).sumCongr (π.sumCongr ρ)) := by
  set g : LeggedPort (V ⊕ W) (A ⊕ B) ≃ LeggedPort (V' ⊕ W') (A' ⊕ B') :=
    (sumPorts e f).sumCongr (π.sumCongr ρ)
  have h : ∀ x, g (unionPorts x) =
      unionPorts (Sum.map (e.sumCongr π) (f.sumCongr ρ) x) := by
    rintro ((⟨v, i⟩ | a) | (⟨w, i⟩ | b)) <;> simp [g, unionPorts]
  refine eq_of_mate fun p => ?_
  obtain ⟨p, rfl⟩ := g.surjective p
  obtain ⟨p, rfl⟩ := unionPorts.surjective p
  rw [map_mate, h]
  rcases p with p | p
  · rw [union_mate_inl, Sum.map_inl, union_mate_inl, map_mate, h, Sum.map_inl]
  · rw [union_mate_inr, Sum.map_inr, union_mate_inr, map_mate, h, Sum.map_inr]

/-- Disjoint union respects moves of the second graph. -/
theorem union_rewire_right (P : LeggedGraph V A) (Q : LeggedGraph W B)
    (f : W × Fin 3 ≃ W' × Fin 3) :
    P.union (Q.rewire f) = (P.union Q).rewire (sumPorts (Equiv.refl _) f) := by
  simpa [rewire, Equiv.sumCongr_refl] using union_map P Q (Equiv.refl _) f (Equiv.refl A)
    (Equiv.refl B)

/-- Disjoint union respects moves of the first graph. -/
theorem union_rewire_left (P : LeggedGraph V A) (Q : LeggedGraph W B)
    (e : V × Fin 3 ≃ V' × Fin 3) :
    (P.rewire e).union Q = (P.union Q).rewire (sumPorts e (Equiv.refl _)) := by
  simpa [rewire, Equiv.sumCongr_refl] using union_map P Q e (Equiv.refl _) (Equiv.refl A)
    (Equiv.refl B)

/-- Disjoint union respects renaming vertices. -/
theorem union_mapVertices (P : LeggedGraph V A) (Q : LeggedGraph W B) (σ : V ≃ V') (τ : W ≃ W') :
    (P.mapVertices σ).union (Q.mapVertices τ) = (P.union Q).mapVertices (σ.sumCongr τ) := by
  refine (union_map P Q _ _ (Equiv.refl A) (Equiv.refl B)).trans ?_
  rw [mapVertices, rewire, Equiv.sumCongr_refl]
  congr 2
  ext ⟨x | x, i⟩ <;> simp

/-- Renaming nothing changes nothing. -/
theorem mapVertices_refl (P : LeggedGraph V A) : P.mapVertices (Equiv.refl V) = P := by
  refine Eq.trans ?_ (rewire_refl P)
  rw [mapVertices]
  congr 1

/-- Disjoint union is commutative up to names. -/
theorem union_comm (P : LeggedGraph V A) (Q : LeggedGraph W B) :
    Q.union P = (P.union Q).map
      (((Equiv.sumComm V W).prodCongr (Equiv.refl _)).sumCongr (Equiv.sumComm A B)) := by
  set g := ((Equiv.sumComm V W).prodCongr (Equiv.refl (Fin 3))).sumCongr (Equiv.sumComm A B)
  have h : ∀ x, g (unionPorts x) = unionPorts x.swap := by
    rintro ((⟨v, i⟩ | a) | (⟨w, i⟩ | b)) <;> simp [g, unionPorts]
  refine eq_of_mate fun p => ?_
  obtain ⟨p, rfl⟩ := g.surjective p
  obtain ⟨p, rfl⟩ := unionPorts.surjective p
  rw [map_mate, h]
  rcases p with p | p
  · rw [union_mate_inl, Sum.swap_inl, union_mate_inr, h, Sum.swap_inl]
  · rw [union_mate_inr, Sum.swap_inr, union_mate_inl, h, Sum.swap_inr]

/-- Disjoint union is associative up to names. -/
theorem union_assoc (P : LeggedGraph V A) (Q : LeggedGraph W B) (S : LeggedGraph U C) :
    P.union (Q.union S) = ((P.union Q).union S).map
      (((Equiv.sumAssoc V W U).prodCongr (Equiv.refl _)).sumCongr (Equiv.sumAssoc A B C)) := by
  set g := ((Equiv.sumAssoc V W U).prodCongr (Equiv.refl (Fin 3))).sumCongr
    (Equiv.sumAssoc A B C)
  have h : ∀ x, g (unionPorts (Sum.map unionPorts id x)) =
      unionPorts (Sum.map id unionPorts (Equiv.sumAssoc _ _ _ x)) := by
    rintro (((⟨v, i⟩ | a) | (⟨w, i⟩ | b)) | (⟨u, i⟩ | c)) <;> simp [g, unionPorts]
  refine eq_of_mate fun p => ?_
  obtain ⟨p, rfl⟩ := g.surjective p
  obtain ⟨p, rfl⟩ := unionPorts.surjective p
  obtain ⟨p, rfl⟩ := (unionPorts.sumCongr (Equiv.refl (LeggedPort U C))).surjective p
  rw [map_mate]
  change (P.union (Q.union S)).mate (g (unionPorts (Sum.map unionPorts id p))) =
    g (((P.union Q).union S).mate (unionPorts (Sum.map unionPorts id p)))
  rw [h]
  rcases p with (p | p) | p
  · simp only [Sum.map_inl, Equiv.sumAssoc_apply_inl_inl, union_mate_inl, id_eq]
    exact (h (.inl (.inl (P.mate p)))).symm
  · simp only [Sum.map_inl, Equiv.sumAssoc_apply_inl_inr, Sum.map_inr, union_mate_inl,
      union_mate_inr]
    exact (h (.inl (.inr (Q.mate p)))).symm
  · simp only [Equiv.sumAssoc_apply_inr, Sum.map_inr, union_mate_inr, id_eq]
    exact (h (.inr (S.mate p))).symm

/-- The graph without vertices, edges and legs. -/
def emptyLegged : LeggedGraph Empty Empty where
  mate := Equiv.refl _
  mate_mate p := rfl
  mate_ne p := p.elim (fun x => x.1.elim) Empty.elim

/-- The empty graph is neutral for disjoint union. -/
theorem union_emptyLegged (P : LeggedGraph V A) :
    P = (P.union emptyLegged).map
      (((Equiv.sumEmpty V Empty).prodCongr (Equiv.refl _)).sumCongr (Equiv.sumEmpty A Empty)) := by
  set g := ((Equiv.sumEmpty V Empty).prodCongr (Equiv.refl (Fin 3))).sumCongr
    (Equiv.sumEmpty A Empty)
  have h : ∀ x, g (unionPorts (.inl x)) = x := by
    rintro (⟨v, i⟩ | a) <;> simp [g, unionPorts]
  refine eq_of_mate fun p => ?_
  obtain ⟨p, rfl⟩ := g.surjective p
  obtain ⟨p, rfl⟩ := unionPorts.surjective p
  rw [map_mate]
  rcases p with p | p
  · rw [union_mate_inl, h, h]
  · exact p.elim (fun x => x.1.elim) Empty.elim

section Classes

variable {R : Type*} [CommRing R] [Fintype V] [Fintype W] [Fintype A] [Fintype B] [Fintype C]
  [Fintype A'] [Fintype B']

/-- A renamed graph has the renamed class. -/
theorem cls_map (P : LeggedGraph V A) (σ : V ≃ W) (π : A ≃ A') :
    cls R (P.map ((σ.prodCongr (Equiv.refl (Fin 3))).sumCongr π)) = mapLegsCls R π (cls R P) := by
  rw [map_sumCongr, mapLegsCls_cls, ← mapLegsCls_cls, ← mapLegsCls_cls]
  exact congrArg _ (cls_mapVertices P σ)

variable (R) in
/-- Disjoint union with a given legged graph, on classes. -/
noncomputable def unionRight (P : LeggedGraph V A) :
    LeggedSpace R B →ₗ[R] LeggedSpace R (A ⊕ B) :=
  liftSpace R (fun _ Q => cls R (P.union Q))
    (fun _ _ Q τ => by
      rw [← cls_mapVertices (R := R) (P.union Q) ((Equiv.refl V).sumCongr τ), mapVertices,
        union_rewire_right, mapVertices]
      congr 2
      ext ⟨x | x, i⟩ <;> simp)
    (fun _ Q v π => by
      classical
      rw [union_rewire_right, sumPorts_atVertex_right, cls_atVertex])
    (fun _ Q v w hvw he => by
      classical
      rw [union_rewire_right, union_rewire_right P (Q.rewire _), union_rewire_right,
        sumPorts_ihxPerm_right]
      refine cls_ihx _ _ _ (fun h => hvw (Sum.inr_injective h)) ?_
      exact (union_mate_inr P Q (.inl (v, 2))).trans (by rw [he]; rfl))

/-- Union with a given graph, on the class of a graph. -/
theorem unionRight_cls (P : LeggedGraph V A) (Q : LeggedGraph W B) :
    unionRight R P (cls R Q) = cls R (P.union Q) := by
  rw [unionRight, liftSpace_cls _ _ _ _ Q (Fintype.equivFin W)]
  refine (congrArg (cls R) ?_).trans
    (cls_mapVertices (P.union Q) ((Equiv.refl V).sumCongr (Fintype.equivFin W)))
  rw [← union_mapVertices, mapVertices, mapVertices]
  congr 1
  exact (mapVertices_refl P).symm

variable (R) in
/-- Disjoint union, as a bilinear map on classes. -/
noncomputable def unionCls :
    LeggedSpace R A →ₗ[R] LeggedSpace R B →ₗ[R] LeggedSpace R (A ⊕ B) :=
  liftSpace R (fun _ P => unionRight R P)
    (fun _ _ P σ => hom_ext fun k Q => by
      rw [unionRight_cls, unionRight_cls, ← cls_mapVertices (R := R) (P.union Q)
        (σ.sumCongr (Equiv.refl _)), ← union_mapVertices]
      refine congrArg (cls R) (congrArg _ ?_)
      exact (mapVertices_refl Q).symm)
    (fun _ P v π => hom_ext fun k Q => by
      classical
      rw [LinearMap.smul_apply, unionRight_cls, unionRight_cls, union_rewire_left,
        ← cls_atVertex _ (Sum.inl v)]
      congr 2
      refine Equiv.ext fun ⟨x, i⟩ => ?_
      rcases x with x | x
      · by_cases hx : x = v <;> simp [atVertex, hx]
      · simp [atVertex])
    (fun n P v w hvw he => hom_ext fun k Q => by
      classical
      simp only [LinearMap.add_apply, LinearMap.zero_apply, unionRight_cls]
      have hl : ∀ P : LeggedGraph (Fin n) A, (P.rewire (ihxPerm v w)).union Q =
          (P.union Q).rewire (ihxPerm (.inl v) (.inl w)) := fun P => by
        rw [union_rewire_left]
        congr 1
        let incl : Fin n × Fin 3 → (Fin n ⊕ Fin k) × Fin 3 := fun p => (.inl p.1, p.2)
        have hinj : Function.Injective incl :=
          fun a b h => Prod.ext (Sum.inl_injective (Prod.mk.inj h).1) (Prod.mk.inj h).2
        refine Equiv.ext fun ⟨x, i⟩ => ?_
        rcases x with x | x
        · rw [sumPorts_inl]
          simp only [ihxPerm, Equiv.Perm.mul_apply]
          show incl (Equiv.swap (v, 0) (v, 1) (Equiv.swap (v, 1) (w, 1) (x, i))) =
            Equiv.swap (incl (v, 0)) (incl (v, 1))
              (Equiv.swap (incl (v, 1)) (incl (w, 1)) (incl (x, i)))
          rw [hinj.swap_apply, hinj.swap_apply]
        · simp [ihxPerm, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
      rw [hl, hl, hl]
      refine cls_ihx _ _ _ (fun h => hvw (Sum.inl_injective h)) ?_
      exact (union_mate_inl P Q (.inl (v, 2))).trans (by rw [he]; rfl))

/-- Union of classes is the class of the union. -/
theorem unionCls_cls (P : LeggedGraph V A) (Q : LeggedGraph W B) :
    unionCls R (cls R P) (cls R Q) = cls R (P.union Q) := by
  rw [unionCls, liftSpace_cls _ _ _ _ P (Fintype.equivFin V), unionRight_cls]
  refine (congrArg (cls R) ?_).trans
    (cls_mapVertices (P.union Q) ((Fintype.equivFin V).sumCongr (Equiv.refl W)))
  rw [← union_mapVertices]
  congr 1
  exact (mapVertices_refl Q).symm

/-- Disjoint union of classes is commutative. -/
theorem unionCls_comm (x : LeggedSpace R A) (y : LeggedSpace R B) :
    unionCls R y x = mapLegsCls R (Equiv.sumComm A B) (unionCls R x y) := by
  refine LinearMap.congr_fun₂ (f := (unionCls R).flip)
    (g := (unionCls R).compr₂ (mapLegsCls R (Equiv.sumComm A B)))
    (hom_ext fun n P => hom_ext fun m Q => ?_) x y
  rw [LinearMap.flip_apply, LinearMap.compr₂_apply, unionCls_cls, unionCls_cls, union_comm,
    cls_map]

/-- Disjoint union of classes is associative. -/
theorem unionCls_assoc (x : LeggedSpace R A) (y : LeggedSpace R B) (z : LeggedSpace R C) :
    unionCls R x (unionCls R y z) =
      mapLegsCls R (Equiv.sumAssoc A B C) (unionCls R (unionCls R x y) z) := by
  refine LinearMap.congr_fun (f := (unionCls R x).comp (unionCls R y))
    (g := (mapLegsCls R (Equiv.sumAssoc A B C)).comp (unionCls R (unionCls R x y)))
    (hom_ext fun k S => ?_) z
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  refine LinearMap.congr_fun (f := (unionCls R x).comp ((unionCls R).flip (cls R S)))
    (g := (mapLegsCls R (Equiv.sumAssoc A B C)).comp
      (((unionCls R).flip (cls R S)).comp (unionCls R x))) (hom_ext fun m Q => ?_) y
  simp only [LinearMap.comp_apply, LinearMap.flip_apply]
  refine LinearMap.congr_fun (f := (unionCls R).flip (unionCls R (cls R Q) (cls R S)))
    (g := (mapLegsCls R (Equiv.sumAssoc A B C)).comp
      (((unionCls R).flip (cls R S)).comp ((unionCls R).flip (cls R Q)))) (hom_ext fun n P => ?_) x
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, unionCls_cls]
  rw [union_assoc, cls_map]

/-- Renaming legs commutes with disjoint union. -/
theorem unionCls_mapLegsCls (π : A ≃ A') (ρ : B ≃ B') (x : LeggedSpace R A)
    (y : LeggedSpace R B) :
    unionCls R (mapLegsCls R π x) (mapLegsCls R ρ y) =
      mapLegsCls R (π.sumCongr ρ) (unionCls R x y) := by
  refine LinearMap.congr_fun₂
    (f := ((unionCls R).comp (mapLegsCls R π)).compl₂ (mapLegsCls R ρ))
    (g := (unionCls R).compr₂ (mapLegsCls R (π.sumCongr ρ)))
    (hom_ext fun n P => hom_ext fun m Q => ?_) x y
  rw [LinearMap.compl₂_apply, LinearMap.compr₂_apply, LinearMap.comp_apply, mapLegsCls_cls,
    mapLegsCls_cls, unionCls_cls, unionCls_cls, mapLegsCls_cls]
  refine congrArg (cls R) ?_
  have := union_map P Q (Equiv.refl _) (Equiv.refl _) π ρ
  simpa [mapLegs, Equiv.sumCongr_refl, Equiv.prodCongr, sumPorts] using this

/-- Renaming legs of the first of two disjoint graphs. -/
theorem unionCls_mapLegsCls_left (π : A ≃ A') (x : LeggedSpace R A) (y : LeggedSpace R B) :
    unionCls R (mapLegsCls R π x) y =
      mapLegsCls R (π.sumCongr (Equiv.refl B)) (unionCls R x y) := by
  rw [← unionCls_mapLegsCls, mapLegsCls_refl]

/-- The empty graph is neutral, on classes. -/
theorem unionCls_empty (x : LeggedSpace R A) :
    mapLegsCls R (Equiv.sumEmpty A Empty) (unionCls R x (cls R emptyLegged)) = x := by
  refine LinearMap.congr_fun (f := (mapLegsCls R (Equiv.sumEmpty A Empty)).comp
    ((unionCls R).flip (cls R emptyLegged))) (g := LinearMap.id) (hom_ext fun n P => ?_) x
  rw [LinearMap.comp_apply, LinearMap.flip_apply, unionCls_cls, LinearMap.id_apply]
  conv_rhs => rw [union_emptyLegged P, cls_map]

end Classes

end Canon.FiniteType.LeggedGraph
