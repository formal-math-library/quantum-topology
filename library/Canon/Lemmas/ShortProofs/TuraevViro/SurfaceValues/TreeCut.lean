/-
Cutting a strand of a string net next to a vertex.
-/
import Canon.Lemmas.CategoryTheory.DualityFunctor
import Canon.Lemmas.StringNet.ExtendedCrossRelations
import Canon.Lemmas.StringNet.CouponSanity
import Canon.Lemmas.StringNet.LoopAdditive

/-!
# Cutting a strand next to a vertex

A vertex that factors at one leg through an object may hand this object over to the strand.  In
particular a strand that starts at a vertex is, modulo what the plaquette of that vertex kills, a
strand coloured by the unit object, with thicker strands at the other edges of the vertex.

## Main results

* `exists_extendedMk_eq_of_factor`: the colour of a strand at a leg that factors.
* `exists_sub_mem_ker_extendedPlaquette`: the cut.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet

section Factor

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M}
  {base : F → D} {Y : F → Option (Center C)}

/-- If the vertices of a graph factor at the leg across `d₀` through the object `W`, then the
strand across `d₀` may be given the colour of `W`, keeping all other strands. -/
theorem exists_extendedMk_eq_of_factor (X : E → C) {B : D → C}
    (χ : ∀ f : F, discSource (Y f) ⟶ listObj B (walk M (base f)))
    (u : ∀ d, B d ⟶ leg M o X d) (d₀ : D) {W : C} (q : B d₀ ⟶ W) (h : W ⟶ leg M o X d₀)
    (hu : u d₀ = q ≫ h) :
    ∃ (X' : E → C) (hX : ∀ e, e ≠ M.edge d₀ → X' e = X e) (θ : W ≅ leg M o X' d₀)
      (v : ∀ d, B d ⟶ leg M o X' d),
      extendedMk k M o base Y X (fun f => χ f ≫ listMap u (walk M (base f))) =
          extendedMk k M o base Y X' (fun f => χ f ≫ listMap v (walk M (base f))) ∧
        v d₀ = q ≫ θ.hom ∧
        ∀ (d : D) (hd : M.edge d ≠ M.edge d₀),
          v d = u d ≫ eqToHom (congrArg (signed (o.1 d)) (hX _ hd).symm) := by
  classical
  rcases hs : o.1 d₀ with _ | _
  · -- the leg is the dual of the strand
    let eL : leg M o X d₀ ≅ ((X (M.edge d₀))ᘁ : C) :=
      eqToIso (congrArg (fun b => signed b (X (M.edge d₀))) hs)
    have aux : ∀ P : C, ExactPairing P W → Nonempty (W ≅ (Pᘁ : C)) :=
      fun P i => ⟨rightDualIso i HasRightDual.exact⟩
    obtain ⟨Wl, ⟨ι⟩⟩ : ∃ Wl : C, Nonempty (W ≅ (Wlᘁ : C)) :=
      ⟨HasLeftDual.leftDual W, aux _ HasLeftDual.exact⟩
    obtain ⟨g₀, hg₀⟩ := rightAdjointMate_surjective (ι.inv ≫ h ≫ eL.hom)
    let X' := Function.update X (M.edge d₀) Wl
    let g : ∀ e, X e ⟶ X' e := fun e =>
      if he : e = M.edge d₀ then eqToHom (congrArg X he) ≫ g₀ ≫
        eqToHom ((Function.update_self (M.edge d₀) Wl X).symm.trans (congrArg X' he.symm))
      else eqToHom (Function.update_of_ne he _ _).symm
    have hleg : (Wlᘁ : C) = leg M o X' d₀ := by
      show (Wlᘁ : C) = signed (o.1 d₀) (Function.update X (M.edge d₀) Wl (M.edge d₀))
      rw [hs, Function.update_self]
      rfl
    have hex : ∀ d, ∃ w : B d ⟶ mixed (o.1 d) (X (M.edge d)) (X' (M.edge d)),
        w ≫ toSource (o.1 d) (g (M.edge d)) = u d ∧
        (∀ hd : d = d₀, w ≫ toTarget (o.1 d) (g (M.edge d)) =
          eqToHom (congrArg B hd) ≫ q ≫ ι.hom ≫ eqToHom (hd ▸ hleg)) ∧
        (∀ hd : M.edge d ≠ M.edge d₀, w ≫ toTarget (o.1 d) (g (M.edge d)) =
          u d ≫ eqToHom (congrArg (signed (o.1 d)) (Function.update_of_ne hd _ _).symm)) := by
      intro d
      by_cases he : M.edge d = M.edge d₀
      · rcases (M.edge_eq_iff d₀ d).1 he.symm with rfl | rfl
        · have hg : g (M.edge d) = g₀ ≫ eqToHom (Function.update_self (M.edge d) _ X).symm := by
            simp [g, X']
          have key : ∀ (b : Bool) (hb : b = false) (Z : C) (hZ : Wl = Z)
              (e₁ : (Wlᘁ : C) = signed b Z) (eL' : signed b (X (M.edge d)) ≅
                ((X (M.edge d))ᘁ : C))
              (_ : eL'.hom = eqToHom (by rw [hb]; rfl)) (v : W ⟶ signed b (X (M.edge d)))
              (_ : g₀ᘁ = ι.inv ≫ v ≫ eL'.hom),
              ∃ w : B d ⟶ mixed b (X (M.edge d)) Z,
                w ≫ toSource b (g₀ ≫ eqToHom hZ) = q ≫ v ∧
                w ≫ toTarget b (g₀ ≫ eqToHom hZ) = q ≫ ι.hom ≫ eqToHom e₁ := by
            intro b hb Z hZ e₁ eL' heL v hv
            subst hb hZ
            refine ⟨q ≫ ι.hom, ?_, ?_⟩
            · show (q ≫ ι.hom) ≫ (g₀ ≫ 𝟙 _)ᘁ = _
              rw [Category.comp_id, hv, heL]
              simp only [Category.assoc, Iso.hom_inv_id_assoc]
              exact congrArg (q ≫ ·) (Category.comp_id v)
            · show (q ≫ ι.hom) ≫ 𝟙 _ = _
              rw [Category.comp_id]
              exact (congrArg (q ≫ ·) (Category.comp_id ι.hom)).symm
          obtain ⟨w, hw₁, hw₂⟩ := key _ hs _ (Function.update_self (M.edge d) _ X).symm hleg eL rfl
            h hg₀
          refine ⟨w, ?_, fun _ => ?_, fun hd => absurd rfl hd⟩
          · rw [hg, hw₁, hu]
          · rw [hg, hw₂]
            simp
        · have hb : o.1 (M.flip d₀) = true := by rw [o.2, hs]; rfl
          have key : ∀ (b : Bool), b = true → ∀ {P Q : C} (m : P ⟶ Q) (v : B (M.flip d₀) ⟶ signed b P),
              ∃ w : B (M.flip d₀) ⟶ mixed b P Q, w ≫ toSource b m = v := by
            rintro _ rfl P Q m v
            exact ⟨v, Category.comp_id _⟩
          obtain ⟨w, hw⟩ := key _ hb (g (M.edge (M.flip d₀))) (u (M.flip d₀))
          exact ⟨w, hw, fun hd => absurd hd (M.flip_ne d₀), fun hd => absurd he hd⟩
      · have hg : g (M.edge d) = eqToHom (Function.update_of_ne he _ _).symm := by simp [g, he]
        have key : ∀ (b : Bool) {P Q : C} (hPQ : P = Q) (v : B d ⟶ signed b P),
            ∃ w : B d ⟶ mixed b P Q, w ≫ toSource b (eqToHom hPQ) = v ∧
              w ≫ toTarget b (eqToHom hPQ) = v ≫ eqToHom (congrArg (signed b) hPQ) := by
          rintro b P _ rfl v
          cases b
          · refine ⟨v, ?_, rfl⟩
            show v ≫ (𝟙 P)ᘁ = v
            rw [rightAdjointMate_id]
            exact Category.comp_id v
          · exact ⟨v, Category.comp_id _, rfl⟩
        obtain ⟨w, hw₁, hw₂⟩ := key (o.1 d) (Function.update_of_ne he Wl X).symm (u d)
        refine ⟨w, hg ▸ hw₁, fun hd => absurd (congrArg M.edge hd) he, fun _ => ?_⟩
        rw [hg, hw₂]
    choose w hw₁ hw₂ hw₃ using hex
    refine ⟨X', fun e he => Function.update_of_ne he _ _, ι ≪≫ eqToIso hleg,
      fun d => w d ≫ toTarget (o.1 d) (g (M.edge d)), ?_, ?_, hw₃⟩
    · have key := extendedMk_slide (k := k) (M := M) (o := o) (base := base) (Y := Y) g
        (fun f => χ f ≫ listMap w (walk M (base f)))
      simp only [Category.assoc, ← listMap_comp, hw₁] at key
      exact key
    · show w d₀ ≫ _ = _
      rw [hw₂ d₀ rfl]
      simp
  · -- the leg is the strand
    have hleg₀ : leg M o X d₀ = X (M.edge d₀) := congrArg (fun b => signed b (X (M.edge d₀))) hs
    let X' := Function.update X (M.edge d₀) W
    let g : ∀ e, X' e ⟶ X e := fun e =>
      if he : e = M.edge d₀ then eqToHom (by rw [he]; exact Function.update_self _ _ _) ≫
        (h ≫ eqToHom hleg₀) ≫ eqToHom (congrArg X he.symm)
      else eqToHom (Function.update_of_ne he _ _)
    have hleg : W = leg M o X' d₀ := by
      show W = signed (o.1 d₀) (Function.update X (M.edge d₀) W (M.edge d₀))
      rw [hs, Function.update_self]
      rfl
    have hex : ∀ d, ∃ w : B d ⟶ mixed (o.1 d) (X' (M.edge d)) (X (M.edge d)),
        w ≫ toTarget (o.1 d) (g (M.edge d)) = u d ∧
        (∀ hd : d = d₀, w ≫ toSource (o.1 d) (g (M.edge d)) =
          eqToHom (congrArg B hd) ≫ q ≫ eqToHom (hd ▸ hleg)) ∧
        (∀ hd : M.edge d ≠ M.edge d₀, w ≫ toSource (o.1 d) (g (M.edge d)) =
          u d ≫ eqToHom (congrArg (signed (o.1 d)) (Function.update_of_ne hd _ _).symm)) := by
      intro d
      by_cases he : M.edge d = M.edge d₀
      · rcases (M.edge_eq_iff d₀ d).1 he.symm with rfl | rfl
        · have hg : g (M.edge d) = eqToHom (Function.update_self (M.edge d) W X) ≫
              h ≫ eqToHom hleg₀ := by
            simp [g, X']
          have key : ∀ (b : Bool) (_ : b = true) (Z : C) (hZ : Z = W) (e₁ : W = signed b Z)
              (e₀ : signed b (X (M.edge d)) = X (M.edge d)) (v : W ⟶ signed b (X (M.edge d))),
              ∃ w : B d ⟶ mixed b Z (X (M.edge d)),
                w ≫ toTarget b (eqToHom hZ ≫ v ≫ eqToHom e₀) = q ≫ v ∧
                w ≫ toSource b (eqToHom hZ ≫ v ≫ eqToHom e₀) = q ≫ eqToHom e₁ := by
            intro b hb Z hZ e₁ e₀ v
            subst hb hZ
            refine ⟨q, ?_, ?_⟩
            · show q ≫ (𝟙 _ ≫ v ≫ 𝟙 _) = _
              simp
            · show q ≫ 𝟙 _ = q ≫ eqToHom e₁
              rfl
          obtain ⟨w, hw₁, hw₂⟩ := key _ hs _ (Function.update_self (M.edge d) W X) hleg hleg₀ h
          refine ⟨w, ?_, fun _ => ?_, fun hd => absurd rfl hd⟩
          · rw [hg, hw₁, hu]
          · rw [hg, hw₂]
            simp
        · have hb : o.1 (M.flip d₀) = false := by rw [o.2, hs]; rfl
          have key : ∀ (b : Bool), b = false → ∀ {P Q : C} (m : P ⟶ Q)
              (v : B (M.flip d₀) ⟶ signed b Q),
              ∃ w : B (M.flip d₀) ⟶ mixed b P Q, w ≫ toTarget b m = v := by
            rintro _ rfl P Q m v
            exact ⟨v, Category.comp_id _⟩
          obtain ⟨w, hw⟩ := key _ hb (g (M.edge (M.flip d₀))) (u (M.flip d₀))
          exact ⟨w, hw, fun hd => absurd hd (M.flip_ne d₀), fun hd => absurd he hd⟩
      · have hg : g (M.edge d) = eqToHom (Function.update_of_ne he _ _) := by simp [g, he]
        have key : ∀ (b : Bool) {P Q : C} (hQP : Q = P) (v : B d ⟶ signed b P),
            ∃ w : B d ⟶ mixed b Q P, w ≫ toTarget b (eqToHom hQP) = v ∧
              w ≫ toSource b (eqToHom hQP) = v ≫ eqToHom (congrArg (signed b) hQP.symm) := by
          rintro b P _ rfl v
          cases b
          · refine ⟨v, Category.comp_id _, ?_⟩
            show v ≫ (𝟙 _)ᘁ = v ≫ 𝟙 _
            rw [rightAdjointMate_id]
            rfl
          · exact ⟨v, Category.comp_id _, rfl⟩
        obtain ⟨w, hw₁, hw₂⟩ := key (o.1 d) (Function.update_of_ne he W X) (u d)
        refine ⟨w, hg ▸ hw₁, fun hd => absurd (congrArg M.edge hd) he, fun _ => ?_⟩
        rw [hg, hw₂]
    choose w hw₁ hw₂ hw₃ using hex
    refine ⟨X', fun e he => Function.update_of_ne he _ _, eqToIso hleg,
      fun d => w d ≫ toSource (o.1 d) (g (M.edge d)), ?_, ?_, hw₃⟩
    · have key := extendedMk_slide (k := k) (M := M) (o := o) (base := base) (Y := Y) g
        (fun f => χ f ≫ listMap w (walk M (base f)))
      simp only [Category.assoc, ← listMap_comp, hw₁] at key
      exact key.symm
    · show w d₀ ≫ _ = _
      rw [hw₂ d₀ rfl]
      simp

end Factor

section Cut

/-- A strand next to an equal strand is cut in two with trace one. -/
theorem exists_traceLeft_eq_id {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] [PivotalCategoryB C] {T Z : C} (hT : T = Z) :
    ∃ (f : (Tᘁ : C) ⊗ Z ⟶ 𝟙_ C) (g : 𝟙_ C ⟶ (Tᘁ : C) ⊗ Z), traceLeft T Z (f ≫ g) = 𝟙 Z := by
  subst hT
  refine ⟨ε_ T (Tᘁ : C), pivotalCoevaluation T, ?_⟩
  have h2 : (ρ_ T).inv ≫ T ◁ pivotalCoevaluation T ≫ (α_ T (Tᘁ : C) T).inv ≫
      pivotalEvaluation T ▷ T ≫ (λ_ T).hom = 𝟙 T :=
    contractLeg_pivotalEvaluation_pivotalCoevaluation T
  calc traceLeft T T (ε_ T (Tᘁ : C) ≫ pivotalCoevaluation T) =
      ((λ_ T).inv ≫ η_ T (Tᘁ : C) ▷ T ≫ (α_ T (Tᘁ : C) T).hom ≫ T ◁ ε_ T (Tᘁ : C) ≫
          (ρ_ T).hom) ≫
        ((ρ_ T).inv ≫ T ◁ pivotalCoevaluation T ≫ (α_ T (Tᘁ : C) T).inv ≫
          pivotalEvaluation T ▷ T ≫ (λ_ T).hom) := by
        dsimp only [traceLeft]
        simp
    _ = _ := by
      rw [h2, ExactPairing.evaluation_coevaluation_assoc]
      simp

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  {base : F → D} {Y : F → Option (Center C)}

/-- **A strand is cut at a vertex.**  Modulo what the plaquette of the vertex at which `d₀`
starts kills, a graph is one with the unit object on the edge of `d₀`, if this edge is not a
loop, and with the old colours on the edges that avoid this vertex. -/
theorem exists_sub_mem_ker_extendedPlaquette (hbase : ∀ f, M.face (base f) = f) {d₀ : D}
    (hne : M.vert (M.flip d₀) ≠ M.vert d₀) (X : E → C)
    (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f) :
    ∃ (X' : E → C) (ψ' : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X' f),
      extendedMk k M o base Y X ψ - extendedMk k M o base Y X' ψ' ∈
          LinearMap.ker (extendedPlaquette k M o base Y (M.vert d₀)) ∧
        Nonempty (leg M o X' d₀ ≅ 𝟙_ C) ∧
        ∀ e, e ≠ M.edge d₀ → (∀ d, M.edge d = e → M.vert d ≠ M.vert d₀) →
          Nonempty (X' e ≅ X e) := by
  classical
  set A : C := leg M o X d₀
  obtain ⟨f, g, hfg⟩ := exists_traceLeft_eq_id (loopAt_of_eq (p := M.vert d₀) rfl A :
    loopAt (M.vert d₀) A (M.vert d₀) = A)
  have hrel := extendedPlaquette_apply_extendedCrossRelation k o base Y hbase A ⟨X, ψ⟩ d₀ (f ≫ g)
  have hS : loopAt (M.vert d₀) A (M.vert ((M.rot⁻¹ * M.flip) d₀)) = 𝟙_ C :=
    loopAt_of_ne (by rwa [← vert_flip_eq_vert_next]) A
  obtain ⟨X', hX, θ, v, heq, -, -⟩ := exists_extendedMk_eq_of_factor (k := k) (o := o)
    (loopColour o (loopAt (M.vert d₀) A) X)
    (fun f' => discCornerDress o base (loopAt (M.vert d₀) A)
      (fun d => η_ (loopAt (M.vert d₀) A (M.vert ((M.rot⁻¹ * M.flip) d))) _) X f' (Y f') (ψ f'))
    (fun d => couponAt o (loopAt (M.vert d₀) A) X d₀ (f ≫ g) d ≫
      loopConv o (loopAt (M.vert d₀) A) X d) d₀
    (W := 𝟙_ C) (f ▷ _ ≫ (λ_ _).hom ≫ eqToHom hS)
    (eqToHom hS.symm ≫ (λ_ _).inv ≫ g ▷ _ ≫ loopConv o (loopAt (M.vert d₀) A) X d₀)
    (by
      rw [couponAt, Function.update_self, comp_whiskerRight]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        Iso.hom_inv_id_assoc])
  refine ⟨X', fun f' => discCornerDress o base (loopAt (M.vert d₀) A)
      (fun d => η_ (loopAt (M.vert d₀) A (M.vert ((M.rot⁻¹ * M.flip) d))) _) X f' (Y f') (ψ f') ≫
        listMap v (walk M (base f')), ?_, ⟨θ.symm⟩, fun e he hfar => ?_⟩
  · have h1 : ∀ f', ψ f' ≫ listMap (legAt o X d₀ (traceLeft _ _ (f ≫ g))) (walk M (base f')) =
        ψ f' := fun f' => by
      rw [hfg, legAt, Function.update_eq_self_iff.2 rfl, listMap_id, Category.comp_id]
    have h2 : ∀ f', listMap (couponAt o (loopAt (M.vert d₀) A) X d₀ (f ≫ g)) (walk M (base f')) ≫
        listMap (loopConv o (loopAt (M.vert d₀) A) X) (walk M (base f')) =
      listMap (fun d => couponAt o (loopAt (M.vert d₀) A) X d₀ (f ≫ g) d ≫
        loopConv o (loopAt (M.vert d₀) A) X d) (walk M (base f')) :=
      fun f' => (listMap_comp _ _ _).symm
    simp only [h1, h2] at hrel
    rw [← heq, LinearMap.mem_ker, ← neg_sub, map_neg, hrel, neg_zero]
  · obtain ⟨d, rfl⟩ := M.edge_surjective e
    have hd : M.edge (posDart M o (M.edge d)) = M.edge d := by
      rcases h : o.1 d with _ | _
      · rw [posDart_edge_of_neg M o h, M.edge_flip_eq]
      · rw [posDart_edge_of_pos M o h]
    have h₁ : loopAt (M.vert d₀) A (M.vert (posDart M o (M.edge d))) = 𝟙_ C :=
      loopAt_of_ne (hfar _ hd) A
    have h₂ : loopAt (M.vert d₀) A
        (M.vert ((M.rot⁻¹ * M.flip) (posDart M o (M.edge d)))) = 𝟙_ C := by
      rw [← vert_flip_eq_vert_next]
      exact loopAt_of_ne (hfar _ ((M.edge_flip_eq _).trans hd)) A
    rw [hX _ he, loopColour, h₁, h₂]
    have aux : ∀ P : C, ExactPairing P (𝟙_ C) → Nonempty ((Pᘁ : C) ≅ 𝟙_ C) :=
      fun P i => ⟨rightDualIso HasRightDual.exact i⟩
    exact ⟨ρ_ _ ≪≫ whiskerRightIso (aux (𝟙_ C) inferInstance).some _ ≪≫ λ_ _⟩

end Cut

end ShortProofs.TuraevViroExtended
