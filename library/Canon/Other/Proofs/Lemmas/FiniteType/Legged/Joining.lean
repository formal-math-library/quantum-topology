import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.ArcJoining
import Canon.Other.Proofs.Lemmas.FiniteType.Legged.Insertion

/-!
# Joining legs in pairs, with a value for circles

An involution without fixed points of some legs of a legged graph says which legs are joined. The
edges joined form the edges of a new graph and possibly circles without vertices, each of which is
worth a fixed scalar. This respects AS and IHX, and joining in two steps is joining at once.
Disjoint union is bilinear on classes.
-/

namespace Canon.FiniteType.LeggedGraph

variable {V W V' W' J J' L L' A B : Type}

/-- The gluing of ports that exchanges the legs in `J` by `σ`. -/
def legGluing (σ : Equiv.Perm J) : Equiv.Perm (LeggedPort V (J ⊕ L)) :=
  (Equiv.refl _).sumCongr (σ.sumCongr (Equiv.refl L))

/-- Gluing legs in pairs is an involution. -/
theorem legGluing_involutive {σ : Equiv.Perm J} (hσ : Function.Involutive σ) :
    Function.Involutive (legGluing (V := V) (L := L) σ) := by
  rintro (x | j | l) <;> simp [legGluing, hσ _]

/-- A port that is not a joined leg. -/
def freePort : LeggedPort V L → LeggedPort V (J ⊕ L) := Sum.map id Sum.inr

/-- An internal end is free. -/
@[simp] theorem freePort_inl (x : V × Fin 3) :
    (freePort (.inl x) : LeggedPort V (J ⊕ L)) = .inl x := rfl

/-- A remaining leg is free. -/
@[simp] theorem freePort_inr (l : L) :
    (freePort (.inr l) : LeggedPort V (J ⊕ L)) = .inr (.inr l) := rfl

/-- Free ports are not glued. -/
theorem legGluing_freePort (σ : Equiv.Perm J) (p : LeggedPort V L) :
    legGluing σ (freePort p) = (freePort p : LeggedPort V (J ⊕ L)) := by
  rcases p with x | l <;> rfl

/-- The ports left by joining, as the fixed points of the gluing. -/
def freePorts (σ : Equiv.Perm J) (hne : ∀ j, σ j ≠ j) :
    LeggedPort V L ≃ {p : LeggedPort V (J ⊕ L) // legGluing σ p = p} where
  toFun p := ⟨freePort p, legGluing_freePort σ p⟩
  invFun
    | ⟨.inl x, _⟩ => .inl x
    | ⟨.inr (.inl j), h⟩ => absurd (Sum.inl.inj (Sum.inr.inj h)) (hne j)
    | ⟨.inr (.inr l), _⟩ => .inr l
  left_inv := by rintro (x | l) <;> rfl
  right_inv := by
    rintro ⟨x | j | l, h⟩
    · rfl
    · exact absurd (Sum.inl.inj (Sum.inr.inj h)) (hne j)
    · rfl

/-- The free ports as fixed points of the gluing. -/
@[simp] theorem coe_freePorts (σ : Equiv.Perm J) (hne : ∀ j, σ j ≠ j) (p : LeggedPort V L) :
    (freePorts (V := V) σ hne p : LeggedPort V (J ⊕ L)) = freePort p := rfl

section Join

variable [Fintype V] [Fintype J] [Fintype L] (G : LeggedGraph V (J ⊕ L)) (σ : Equiv.Perm J)
  (hσ : Function.Involutive σ) (hne : ∀ j, σ j ≠ j)

open scoped Classical in
/-- The legged graph whose edges are those of `G` joined at the legs exchanged by `σ`; circles
without vertices are left out. -/
noncomputable def joinLegs : LeggedGraph V L where
  mate := (freePorts σ hne).symm.permCongr (glueArcs G.mate_mate (legGluing_involutive hσ))
  mate_mate p := by
    simp [Equiv.permCongr_apply, glueArcs_involutive G.mate_mate (legGluing_involutive hσ) _]
  mate_ne p h := glueArcs_apply_ne G.mate_mate (legGluing_involutive hσ) G.mate_ne
    (freePorts σ hne p)
    (by simpa [Equiv.permCongr_apply, Equiv.symm_apply_eq] using h)

/-- The number of circles made by joining. -/
noncomputable def numJoinCircles : ℕ := numCircles G.mate (legGluing σ)

/-- The other end of an edge after joining is the other free port on its path. -/
theorem mk_joinLegs_mate (p : LeggedPort V L) :
    Quot.mk (ArcStep G.mate (legGluing σ)) (freePort ((joinLegs G σ hσ hne).mate p)) =
      Quot.mk _ (freePort p) := by
  classical
  have := mk_glueArcs G.mate_mate (legGluing_involutive hσ) (freePorts σ hne p)
  rw [← coe_freePorts σ hne ((joinLegs G σ hσ hne).mate p)]
  simpa [joinLegs, Equiv.permCongr_apply] using this

/-- The other end of an edge after joining is found on the path. -/
theorem joinLegs_mate_eq {p q : LeggedPort V L}
    (h : Quot.mk (ArcStep G.mate (legGluing σ)) (freePort q) = Quot.mk _ (freePort p))
    (hne' : q ≠ p) : (joinLegs G σ hσ hne).mate p = q := by
  classical
  have := glueArcs_eq_of_mk_eq G.mate_mate (legGluing_involutive hσ)
    (a := freePorts σ hne p) (b := freePorts σ hne q) h ((freePorts σ hne).injective.ne hne')
  simp [joinLegs, Equiv.permCongr_apply, this]

/-- An edge without joined legs stays. -/
theorem joinLegs_mate_of_mate {p q : LeggedPort V L} (h : G.mate (freePort p) = freePort q) :
    (joinLegs G σ hσ hne).mate p = q := by
  refine joinLegs_mate_eq G σ hσ hne (by rw [← h, mk_arc]) ?_
  rintro rfl
  exact G.mate_ne _ h

variable {G σ}

/-- Joining commutes with renaming ports that respects the joined legs. -/
theorem joinLegs_map [Fintype V'] [Fintype J'] [Fintype L'] {σ' : Equiv.Perm J'}
    (hσ' : Function.Involutive σ') (hne' : ∀ j, σ' j ≠ j) (e : V × Fin 3 ≃ V' × Fin 3)
    (π : J ≃ J') (ρ : L ≃ L') (hπ : ∀ j, π (σ j) = σ' (π j)) :
    joinLegs (G.map (e.sumCongr (π.sumCongr ρ))) σ' hσ' hne' =
        (joinLegs G σ hσ hne).map (e.sumCongr ρ) ∧
      numJoinCircles (G.map (e.sumCongr (π.sumCongr ρ))) σ' = numJoinCircles G σ := by
  set g : LeggedPort V (J ⊕ L) ≃ LeggedPort V' (J' ⊕ L') := e.sumCongr (π.sumCongr ρ)
  have hm : ∀ x, g (G.mate x) = (G.map g).mate (g x) := fun x => (map_mate g G x).symm
  have hgl : ∀ x, g (legGluing σ x) = legGluing σ' (g x) := by
    rintro (x | j | l) <;> simp [g, legGluing, hπ]
  have hfree : ∀ q : LeggedPort V L, freePort (e.sumCongr ρ q) = g (freePort q) := by
    rintro (x | l) <;> rfl
  refine ⟨eq_of_mate fun p => ?_, (numCircles_congr g hm hgl).symm⟩
  obtain ⟨p, rfl⟩ := (e.sumCongr ρ).surjective p
  rw [map_mate]
  refine joinLegs_mate_eq _ _ hσ' hne' ?_ ((e.sumCongr ρ).injective.ne
    ((joinLegs G σ hσ hne).mate_ne p))
  rw [hfree, hfree]
  exact congrArg (Quot.map g fun x y h => by
    rcases h with rfl | rfl
    · exact Or.inl (hm x)
    · exact Or.inr (hgl x)) (mk_joinLegs_mate G σ hσ hne p)

/-- Joining commutes with moving internal ends. -/
theorem joinLegs_rewire [Fintype V'] (e : V × Fin 3 ≃ V' × Fin 3) :
    joinLegs (G.rewire e) σ hσ hne = (joinLegs G σ hσ hne).rewire e ∧
      numJoinCircles (G.rewire e) σ = numJoinCircles G σ := by
  have := joinLegs_map (G := G) hσ hne hσ hne e (Equiv.refl J) (Equiv.refl L) fun _ => rfl
  rwa [Equiv.sumCongr_refl] at this

end Join

section Classes

variable {R : Type*} [CommRing R] [Fintype V] [Fintype W] [Fintype J] [Fintype L]

/-- The class after joining, each circle counting as the scalar `c`. -/
noncomputable def joinValue (c : R) (G : LeggedGraph V (J ⊕ L)) (σ : Equiv.Perm J)
    (hσ : Function.Involutive σ) (hne : ∀ j, σ j ≠ j) : LeggedSpace R L :=
  c ^ numJoinCircles G σ • cls R (joinLegs G σ hσ hne)

variable (c : R) {σ : Equiv.Perm J} (hσ : Function.Involutive σ) (hne : ∀ j, σ j ≠ j)

/-- The value of joining does not depend on the names of the vertices. -/
theorem joinValue_mapVertices (G : LeggedGraph V (J ⊕ L)) (τ : V ≃ W) :
    joinValue c (G.mapVertices τ) σ hσ hne = joinValue c G σ hσ hne := by
  obtain ⟨h₁, h₂⟩ := joinLegs_rewire (G := G) hσ hne (τ.prodCongr (Equiv.refl (Fin 3)))
  simp only [joinValue, mapVertices, h₁, h₂]
  exact congrArg _ (cls_mapVertices (joinLegs G σ hσ hne) τ)

variable (R) in
/-- Joining legs in pairs, each circle counting as `c`, on classes. -/
noncomputable def joinLegsCls : LeggedSpace R (J ⊕ L) →ₗ[R] LeggedSpace R L :=
  liftSpace R (fun _ G => joinValue c G σ hσ hne)
    (fun _ _ G τ => joinValue_mapVertices c hσ hne G τ)
    (fun _ G v π => by
      obtain ⟨h₁, h₂⟩ := joinLegs_rewire (G := G) hσ hne (atVertex v π)
      simp only [joinValue, h₁, h₂, cls_atVertex]
      exact smul_comm _ _ _)
    (fun _ G v w hvw he => by
      obtain ⟨h₁, h₂⟩ := joinLegs_rewire (G := G) hσ hne (ihxPerm v w)
      obtain ⟨h₃, h₄⟩ := joinLegs_rewire (G := G.rewire (ihxPerm v w)) hσ hne (ihxPerm v w)
      simp only [joinValue, h₁, h₂, h₃, h₄, ← smul_add]
      rw [cls_ihx _ v w hvw (joinLegs_mate_of_mate G σ hσ hne he), smul_zero])

/-- Joining on the class of a graph. -/
theorem joinLegsCls_cls (G : LeggedGraph V (J ⊕ L)) :
    joinLegsCls R c hσ hne (cls R G) = joinValue c G σ hσ hne := by
  rw [joinLegsCls, liftSpace_cls _ _ _ _ G (Fintype.equivFin V), joinValue_mapVertices]

/-- Joining and renaming legs commute. -/
theorem joinLegsCls_mapLegsCls [Fintype J'] [Fintype L'] {σ' : Equiv.Perm J'}
    (hσ' : Function.Involutive σ') (hne' : ∀ j, σ' j ≠ j) (π : J ≃ J') (ρ : L ≃ L')
    (hπ : ∀ j, π (σ j) = σ' (π j)) (u : LeggedSpace R (J ⊕ L)) :
    joinLegsCls R c hσ' hne' (mapLegsCls R (π.sumCongr ρ) u) =
      mapLegsCls R ρ (joinLegsCls R c hσ hne u) := by
  refine LinearMap.congr_fun (f := joinLegsCls R c hσ' hne' ∘ₗ mapLegsCls R (π.sumCongr ρ))
    (g := mapLegsCls R ρ ∘ₗ joinLegsCls R c hσ hne) (hom_ext fun n D => ?_) u
  obtain ⟨h₁, h₂⟩ := joinLegs_map (G := D) hσ hne hσ' hne' (Equiv.refl _) π ρ hπ
  rw [LinearMap.comp_apply, LinearMap.comp_apply, mapLegsCls_cls, joinLegsCls_cls,
    joinLegsCls_cls, joinValue, joinValue, map_smul, mapLegsCls_cls]
  rw [mapLegs, h₁, h₂]
  rfl

section Compose

variable [Fintype A] [Fintype B] {σ₁ : Equiv.Perm A} {σ₂ : Equiv.Perm B}
  (h₁ : Function.Involutive σ₁) (h₁' : ∀ j, σ₁ j ≠ j) (h₂ : Function.Involutive σ₂)
  (h₂' : ∀ j, σ₂ j ≠ j)

omit [Fintype A] [Fintype B] in
/-- Two pairings together are involutive exactly when both are. -/
theorem sumCongr_involutive : Function.Involutive (σ₁.sumCongr σ₂) ↔
    Function.Involutive σ₁ ∧ Function.Involutive σ₂ := by
  refine ⟨fun h => ⟨fun a => by simpa using h (.inl a), fun b => by simpa using h (.inr b)⟩, ?_⟩
  rintro ⟨ha, hb⟩ (a | b) <;> simp [ha _, hb _]

omit [Fintype A] [Fintype B] in
include h₁' h₂' in
/-- Two pairings without fixed points have none together. -/
theorem sumCongr_ne : ∀ j, σ₁.sumCongr σ₂ j ≠ j := by
  rintro (a | b) <;> simp [h₁', h₂']

/-- Joining in two steps is joining at once, circles included. -/
theorem joinLegs_compose (G : LeggedGraph V (A ⊕ (B ⊕ L))) :
    joinLegs (joinLegs G σ₁ h₁ h₁') σ₂ h₂ h₂' =
        joinLegs (G.mapLegs (Equiv.sumAssoc A B L).symm) (σ₁.sumCongr σ₂)
          (sumCongr_involutive.2 ⟨h₁, h₂⟩) (sumCongr_ne h₁' h₂') ∧
      numJoinCircles (G.mapLegs (Equiv.sumAssoc A B L).symm) (σ₁.sumCongr σ₂) =
        numJoinCircles G σ₁ + numJoinCircles (joinLegs G σ₁ h₁ h₁') σ₂ := by
  classical
  set a := (Equiv.refl (V × Fin 3)).sumCongr (Equiv.sumAssoc A B L)
  set g : Equiv.Perm (LeggedPort V (A ⊕ (B ⊕ L))) :=
    (Equiv.refl _).sumCongr (σ₁.sumCongr (σ₂.sumCongr (Equiv.refl L)))
  have hg : Function.Involutive g := by
    rintro (x | j | j | l) <;> simp [g, h₁ _, h₂ _]
  set G' := G.mapLegs (Equiv.sumAssoc A B L).symm
  have hm : ∀ x, a (G'.mate x) = G.mate (a x) := fun x => by
    rw [show G' = G.map a.symm from rfl, map_mate_apply, a.apply_symm_apply]
    rfl
  have hag : ∀ x, a (legGluing (σ₁.sumCongr σ₂) x) = g (a x) := by
    rintro (x | (j | j) | l) <;> simp [a, g, legGluing]
  set g₂ : Equiv.Perm (LeggedPort V (A ⊕ (B ⊕ L))) :=
    (Equiv.refl _).sumCongr ((Equiv.refl A).sumCongr (σ₂.sumCongr (Equiv.refl L)))
  have hg₁ := legGluing_involutive (V := V) (L := B ⊕ L) h₁
  have hg₂ : Function.Involutive g₂ := by
    rintro (x | j | j | l) <;> simp [g₂, h₂ _]
  have hsplit : ∀ x, g x = legGluing σ₁ x ∧ g₂ x = x ∨ g x = g₂ x ∧ legGluing σ₁ x = x := by
    rintro (x | j | j | l) <;> simp [g, g₂, legGluing]
  set M := joinLegs G σ₁ h₁ h₁'
  set b := freePorts (V := V) (L := B ⊕ L) σ₁ h₁'
  have hbm : ∀ x, b (M.mate x) = glueArcs G.mate_mate hg₁ (b x) := fun x => by
    simp [b, M, joinLegs, Equiv.permCongr_apply]
    convert rfl using 3
    congr 1
    exact Subsingleton.elim _ _
  have hbg : ∀ x, b (legGluing σ₂ x) = restGluing hg₂
      (fun x h => fixed_step_apply hg₂ hsplit h) (b x) := by
    rintro (x | j | l) <;> exact Subtype.ext rfl
  constructor
  · refine eq_of_mate fun p => (joinLegs_mate_eq _ _ _ _ ?_
      ((joinLegs M σ₂ h₂ h₂').mate_ne p)).symm
    have key := (mk_eq_mk_compose G.mate_mate hg hg₁ hg₂ hsplit (b (freePort p))
      (b (freePort ((joinLegs M σ₂ h₂ h₂').mate p)))).2 ?_
    · have hrel : ∀ x y, ArcStep G.mate g x y →
          ArcStep G'.mate (legGluing (σ₁.sumCongr σ₂)) (a.symm x) (a.symm y) := by
        intro x y h
        obtain ⟨x, rfl⟩ := a.surjective x
        rcases h with rfl | rfl
        · exact Or.inl (by rw [← hm, a.symm_apply_apply, a.symm_apply_apply])
        · exact Or.inr (by rw [← hag, a.symm_apply_apply, a.symm_apply_apply])
      have := congrArg (Quot.map a.symm hrel) key
      have hport : ∀ q : LeggedPort V L, a.symm (b (freePort q)) = freePort q := by
        rintro (x | l) <;> rfl
      simpa [Quot.map, hport] using this
    · exact congrArg (Quot.map b fun x y h => by
        rcases h with rfl | rfl
        · exact Or.inl (hbm x)
        · exact Or.inr (hbg x)) (mk_joinLegs_mate M σ₂ h₂ h₂' p)
  · refine (numCircles_congr a hm hag).trans ((numCircles_compose G.mate_mate hg hg₁ hg₂
      hsplit).trans ?_)
    exact congrArg₂ (· + ·) rfl (numCircles_congr b hbm hbg).symm

/-- Joining in two steps is joining at once, on classes. -/
theorem joinLegsCls_compose (u : LeggedSpace R (A ⊕ (B ⊕ L))) :
    joinLegsCls R c h₂ h₂' (joinLegsCls R c h₁ h₁' u) =
      joinLegsCls R c (sumCongr_involutive.2 ⟨h₁, h₂⟩) (sumCongr_ne h₁' h₂')
        (mapLegsCls R (Equiv.sumAssoc A B L).symm u) := by
  refine LinearMap.congr_fun (f := joinLegsCls R c h₂ h₂' ∘ₗ joinLegsCls R c h₁ h₁')
    (g := joinLegsCls R c (sumCongr_involutive.2 ⟨h₁, h₂⟩) (sumCongr_ne h₁' h₂') ∘ₗ
      mapLegsCls R (Equiv.sumAssoc A B L).symm) (hom_ext fun n D => ?_) u
  obtain ⟨e₁, e₂⟩ := joinLegs_compose h₁ h₁' h₂ h₂' D
  simp only [LinearMap.comp_apply, mapLegsCls_cls, joinLegsCls_cls, joinValue, map_smul, smul_smul]
  rw [e₁, e₂, pow_add]

end Compose

end Classes

end Canon.FiniteType.LeggedGraph
