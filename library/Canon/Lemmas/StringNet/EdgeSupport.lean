import Canon.Lemmas.StringNet.ClosedFunctional
import Canon.Lemmas.StringNet.EdgeErasureLift
import Canon.Lemmas.StringNet.EdgeMoveChoices
import Canon.Lemmas.StringNet.EdgeMoveUnitary
import Canon.Lemmas.StringNet.SideEquiv

/-!
# Erasing an edge inside one side of a cut keeps the spectrum

The operator of the erasure of an edge changes only the two faces at the edge. When both are on
one side of a cut it is a partial isometry of the local data of that side and the identity on the
others, so the normalised Schmidt spectrum of the amplitudes across the cut is the same.

## Main results

* `StringNet.cutSpectrumSum_compl`: the two sides have one spectrum.
* `StringNet.cutSpectrumSum_eraseEdgeNet`: erasing an edge inside a side keeps the spectrum.
-/

universe v u t

open CategoryTheory MonoidalCategory Autonomous TensorCat DaggerCategory
open scoped ComplexConjugate

namespace StringNet

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] [DaggerCategory C] [IsFusion ℂ C] [IsCStarFusion C]
  {B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W)}
  (hB : ∀ W i j, B W i ≫ dagger (B W j) = if i = j then 𝟙 (𝟙_ C) else 0)

omit [IsSpherical C] [IsCStarFusion C] [DaggerCategory C] in
/-- The two sides of a cut have the same spectrum. -/
theorem cutSpectrumSum_compl (r : SimpleClass C → ℂ) {D V E F : Type t} [Finite D]
    {M : CombinatorialMapB D V E F} {o : Orientation M} {base : F → D}
    (hbase : ∀ f, M.face (base f) = f) (φ : space ℂ C M o base →ₗ[ℂ] ℂ) (R : Set F)
    {f₀ : ℝ → ℝ} (hf₀ : f₀ 0 = 0) :
    cutSpectrumSum B r f₀ hbase φ Rᶜ = cutSpectrumSum B r f₀ hbase φ R := by
  classical
  have : Finite F := Finite.of_surjective _ M.face_surjective
  let _ := Fintype.ofFinite F
  rw [cutSpectrumSum_def, cutSpectrumSum_def]
  exact schmidtSum_sideAmplitude_compl hbase B _ R hf₀

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
  (hd : base (M.face d) = d) (hd' : base (M.face (M.flip d)) = M.flip d)
  (hbase : ∀ f, ι (base' f) = (M.rot⁻¹ * M.flip) d ∨ base (M.face (ι (base' f))) = ι (base' f))
  (hbase' : ∀ f, M'.face (base' f) = f)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsSpherical C] [IsFusion ℂ C]
  [IsCStarFusion C] [DaggerCategory C] in
include hbase' in
/-- The vertex in the new face depends only on the labels and indices at the two faces at the
erased edge. -/
theorem eraseEdgeVertex_frame_congr (hbaseM : ∀ f, M.face (base f) = f)
    (p p₁ : StateIndex C M o base)
    (hl : ∀ z, M.face z = M.face d ∨ M.face z = M.face (M.flip d) →
      p.1 (M.edge z) = p₁.1 (M.edge z))
    (hi : (p.2 (M.face d)).1 = (p₁.2 (M.face d)).1)
    (hi' : (p.2 (M.face (M.flip d))).1 = (p₁.2 (M.face (M.flip d))).1)
    {f' : F'} (hx : ι (base' f') = (M.rot⁻¹ * M.flip) d) :
    ∃ e : boundaryWord M' o' base' (fun e => (p.1 (h.edgeMap e)).out) f' =
        boundaryWord M' o' base' (fun e => (p₁.1 (h.edgeMap e)).out) f',
      eraseEdgeVertex h ho hd hd' hbase (fun e => (p.1 e).out) (fun f => B _ (p.2 f)) f' ≫
          eqToHom e =
        eraseEdgeVertex h ho hd hd' hbase (fun e => (p₁.1 e).out) (fun f => B _ (p₁.2 f)) f' := by
  classical
  have hc : EraseCompatible M M' ι d o o' base base' := ⟨h, ho, hd, hd', hbase', hbase⟩
  let X : E → C := fun e => (p.1 e).out
  let Y : E → C := fun e => (p₁.1 e).out
  let g : ∀ y, leg M o X y ⟶ leg M o Y y := fun y =>
    if hy : p.1 (M.edge y) = p₁.1 (M.edge y) then
      eqToHom (congrArg (fun a : SimpleClass C => signed (o.1 y) a.out) hy) else 0
  let g' : ∀ x, leg M' o' (fun e => X (h.edgeMap e)) x ⟶
      leg M' o' (fun e => Y (h.edgeMap e)) x := fun x =>
    eqToHom (leg_eraseEdge h ho X x) ≫ g (ι x) ≫ eqToHom (leg_eraseEdge h ho Y x).symm
  have hg : ∀ x, g' x ≫ eqToHom (leg_eraseEdge h ho Y x) =
      eqToHom (leg_eraseEdge h ho X x) ≫ g (ι x) := fun x => by simp [g']
  have hed : p.1 (M.edge d) = p₁.1 (M.edge d) := hl d (Or.inl rfl)
  have hev : (g (M.flip d) ⊗ₘ g d) ≫ legPairing o Y d = legPairing o X d := by
    have gen : ∀ (A A' : C) (_ : A = A') (P Q : C → C) (ev : ∀ A, P A ⊗ Q A ⟶ 𝟙_ C) (S S' : C)
        (hS : S ⊗ Q A = P A ⊗ Q A) (hS' : S' ⊗ Q A' = P A' ⊗ Q A') (e₁ : S = S')
        (e₂ : Q A = Q A'),
        (eqToHom e₁ ⊗ₘ eqToHom e₂) ≫ (eqToHom hS' ≫ ev A') = eqToHom hS ≫ ev A := by
      intro A A' hA P Q ev S S' hS hS' e₁ e₂
      subst hA e₁
      simp
    simp only [g, dif_pos hed, dif_pos (hl _ (Or.inr rfl)), legPairing]
    exact gen _ _ (congrArg (fun a : SimpleClass C => a.out) hed) (fun A => signed (!o.1 d) A)
      (fun A => signed (o.1 d) A) (fun A => signedPairing (o.1 d) A) _ _ _ _ _ _
  have hnat := eraseEdgeVertex_natural h ho ho hd hd' hbase hbase' X Y g g' hg hev
    (fun f => B _ (p.2 f)) f'
  have hwalk : ∀ f, f = M.face d ∨ f = M.face (M.flip d) → ∀ y ∈ walk M (base f),
      p.1 (M.edge y) = p₁.1 (M.edge y) := fun f hf y hy => hl y (by
    rwa [(mem_walk_base_iff M hbaseM f y).1 hy])
  have hface : ∀ f, f = M.face d ∨ f = M.face (M.flip d) → (p.2 f).1 = (p₁.2 f).1 := by
    rintro f (rfl | rfl)
    exacts [hi, hi']
  have hframe : ∀ f, f = M.face d ∨ f = M.face (M.flip d) →
      B (boundaryWord M o base X f) (p.2 f) ≫ listMap g (walk M (base f)) =
        B (boundaryWord M o base Y f) (p₁.2 f) := by
    intro f hf
    have e : boundaryWord M o base X f = boundaryWord M o base Y f := listObj_congr fun y hy =>
      congrArg (fun a : SimpleClass C => signed (o.1 y) a.out) (hwalk f hf y hy)
    have hmap : listMap g (walk M (base f)) = eqToHom e := by
      rw [← listMap_dartCast M o (fun y => p.1 (M.edge y)) (fun y => p₁.1 (M.edge y)) _
        (hwalk f hf) e]
      exact listMap_congr fun y hy => by simp only [g, dartCast]
    rw [hmap, frame_comp_eqToHom B e]
    exact congrArg _ (Fin.ext (hface f hf))
  have hwalk' : ∀ x ∈ walk M' (base' f'), p.1 (M.edge (ι x)) = p₁.1 (M.edge (ι x)) := by
    intro x hx'
    have hm : ι x ∈ (walk M' (base' f')).map ι := List.mem_map_of_mem hx'
    rw [hc.map_walk_new f' hx] at hm
    rcases List.mem_append.1 hm with hm | hm
    · refine hwalk _ (Or.inl rfl) _ ?_
      rw [hc.walk_face]
      exact List.mem_cons_of_mem _ hm
    · refine hwalk _ (Or.inr rfl) _ ?_
      rw [hc.walk_face_flip]
      exact List.mem_cons_of_mem _ hm
  have e : boundaryWord M' o' base' (fun e => (p.1 (h.edgeMap e)).out) f' =
      boundaryWord M' o' base' (fun e => (p₁.1 (h.edgeMap e)).out) f' :=
    listObj_congr fun x hx' => by
      simp only [h.edgeMap_edge, leg, hwalk' x hx']
  have hmap' : listMap g' (walk M' (base' f')) = eqToHom e := by
    rw [← listMap_dartCast M' o' (fun x => p.1 (h.edgeMap (M'.edge x)))
      (fun x => p₁.1 (h.edgeMap (M'.edge x))) _
      (fun x hx' => by simpa only [h.edgeMap_edge] using hwalk' x hx') e]
    refine listMap_congr fun x hx' => ?_
    simp only [g', g, dartCast, dif_pos (hwalk' x hx'),
      dif_pos (show p.1 (h.edgeMap (M'.edge x)) = p₁.1 (h.edgeMap (M'.edge x)) by
        simpa only [h.edgeMap_edge] using hwalk' x hx'), eqToHom_trans]
  refine ⟨e, ?_⟩
  rw [← hmap', ← hnat]
  simp only [eraseEdgeVertex, dif_pos hx]
  rw [hframe _ (Or.inl rfl), hframe _ (Or.inr rfl)]

variable (hU : ∀ X : C, dagger (η_ X (Xᘁ : C)) = pivotalEvaluation X)
  {r : SimpleClass C → ℂ} (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim ℂ i.out)
  (hreal : ∀ i, conj (r i) = r i) {R : Set F} {R' : Set F'}

include hU hB hr hreal in
/-- Erasing an edge with both faces in `R` keeps the spectrum across the cut. -/
theorem cutSpectrumSum_eraseEdgeNet_of_mem (hbaseM : ∀ f, M.face (base f) = f)
    (h1 : M.face d ∈ R) (h2 : M.face (M.flip d) ∈ R)
    (hR' : ∀ x, M'.face x ∈ R' ↔ M.face (ι x) ∈ R) (φ' : space ℂ C M' o' base' →ₗ[ℂ] ℂ)
    {f₀ : ℝ → ℝ} (hf₀ : f₀ 0 = 0) :
    cutSpectrumSum B r f₀ hbaseM (φ' ∘ₗ eraseEdgeNet ℂ C h ho hd hd' hbase hbase') R =
      cutSpectrumSum B r f₀ hbase' φ' R' := by
  classical
  have : Finite F := Finite.of_surjective _ M.face_surjective
  let _ := Fintype.ofFinite F
  have : Finite F' := Finite.of_surjective _ M'.face_surjective
  let _ := Fintype.ofFinite F'
  have hc : EraseCompatible M M' ι d o o' base base' := ⟨h, ho, hd, hd', hbase', hbase⟩
  have hmem : ∀ f, (f = M.face d ∨ f = M.face (M.flip d)) → f ∈ R := by
    rintro f (rfl | rfl)
    exacts [h1, h2]
  -- a face outside `R'` is a face outside `R`
  have houtR : ∀ f : ↥R'ᶜ, M.face (ι (base' f.1)) ∉ R := fun f hf =>
    f.2 (by simpa only [hbase'] using (hR' (base' f.1)).2 hf)
  have hnew : ∀ f : ↥R'ᶜ, ι (base' f.1) ≠ (M.rot⁻¹ * M.flip) d := fun f hx =>
    houtR f (hmem _ ((hc.new_iff f.1).2 hx))
  have hmap : ∀ f ∉ R, h.faceMap f ∉ R' ∧ M.face (ι (base' (h.faceMap f))) = f := by
    intro f hf
    obtain ⟨x, rfl⟩ := M.face_surjective f
    have he : h.faceMap (M.face (ι (base' (h.faceMap (M.face x))))) = h.faceMap (M.face x) := by
      rw [h.faceMap_face, hbase']
    rcases (h.faceMap_eq_iff _ _).1 he with h3 | ⟨-, h3⟩
    · refine ⟨fun hx => hf ?_, h3⟩
      have := (hR' (base' (h.faceMap (M.face x)))).1 (by rwa [hbase'])
      rwa [h3] at this
    · exact absurd (hmem _ h3) hf
  let π : ↥R'ᶜ ≃ ↥Rᶜ :=
    { toFun := fun f => ⟨M.face (ι (base' f.1)), houtR f⟩
      invFun := fun f => ⟨h.faceMap f.1, (hmap f.1 f.2).1⟩
      left_inv := fun f => Subtype.ext (by
        change h.faceMap (M.face (ι (base' f.1))) = f.1
        rw [h.faceMap_face, hbase'])
      right_inv := fun f => Subtype.ext (hmap f.1 f.2).2 }
  have hwalk : ∀ f : ↥R'ᶜ, (walk M' (base' f.1)).map ι = walk M (base (π f).1) := fun f =>
    hc.map_walk_old f.1 (hnew f)
  let T := weightedEraseEdge ℂ (C := C) h ho hd hd' hbase hbase' r
  -- the matrix entries of the move
  have hkey : ∀ (p : StateIndex C M o base) (q : StateIndex C M' o' base'),
      stateInner (T (stateVec B p)) (stateVec B q) =
        r (p.1 (M.edge d)) * stateBra q.1 (fun f => B _ (q.2 f))
          (labelIncl ℂ C M' o' base' (fun e => p.1 (h.edgeMap e))
            (labelTprod ℂ M' o' base' (fun e => p.1 (h.edgeMap e))
              (eraseEdgeVertex h ho hd hd' hbase (fun e => (p.1 e).out)
                fun f => B _ (p.2 f)))) := by
    intro p q
    have key := weightedEraseEdge_labelIncl ℂ h ho hd hd' hbase hbase' r p.1
      (PiTensorProduct.tprod ℂ fun f => B _ (p.2 f))
    rw [eraseEdgeTensor_tprod] at key
    refine (congrArg (fun y => stateInner y (stateVec B q)) key).trans ?_
    rw [stateInner_smul_left, stateVec, stateInner_labelIncl_labelTprod]
    rfl
  have hold : ∀ (p : StateIndex C M o base) (f' : F')
      (j : Fin (Module.finrank ℂ (𝟙_ C ⟶
        boundaryWord M' o' base' (fun e => (p.1 (h.edgeMap e)).out) f'))),
      ι (base' f') ≠ (M.rot⁻¹ * M.flip) d →
      daggerInner (eraseEdgeVertex h ho hd hd' hbase (fun e => (p.1 e).out)
          (fun f => B _ (p.2 f)) f') (B _ j) =
        if (p.2 (M.face (ι (base' f')))).1 = j.1 then 1 else 0 := by
    intro p f' j hx
    simp only [eraseEdgeVertex, dif_neg hx, frame_comp_eqToHom, daggerInner_frame B hB,
      Fin.ext_iff, Fin.val_cast]
  rw [cutSpectrumSum_def, cutSpectrumSum_def]
  refine schmidtSum_sideAmplitude_eq_of_supported hbaseM hbase' B hB T
    (weightedAddEdge ℂ h ho hd hd' hbase hbase' r)
    (isStateAdjoint_weightedEraseEdge hU h ho hd hd' hbase hbase' r hr hreal)
    (LinearMap.congr_fun (weightedEraseEdge_comp_weightedAddEdge ℂ h ho hd hd' hbase hbase' r hr))
    _ _ 1 one_ne_zero (fun x => ?_) R R' (sideEquiv hbaseM hbase' h.injective π hwalk ho)
    (fun p q hm => ?_) (fun p q p₁ q₁ hσ hσ₁ hp hq => ?_)
    (fun p q hσ z => exists_faceDataOf_glueSides_iff hbaseM hbase' h.injective ho π hwalk hR'
      (fun x _ => (h.flip_apply x).symm) p q hσ z) hf₀
  · rw [one_mul]
    exact (congrArg φ' (LinearMap.congr_fun
      (weightedDualGraphMap_comp_weightedEraseEdge ℂ h ho hd hd' hbase hbase' r) x)).symm
  · rw [hkey] at hm
    obtain ⟨l', j⟩ := q
    obtain rfl : (fun e => p.1 (h.edgeMap e)) = l' := by
      by_contra hne
      exact hm (by rw [stateBra_labelIncl_of_ne hne, mul_zero])
    rw [stateBra_labelIncl_self] at hm
    refine (sideEquiv_sideOf_eq_iff hbaseM hbase' h.injective π hwalk ho p _).2 fun f =>
      ⟨fun x _ => congrArg p.1 (h.edgeMap_edge x), ?_⟩
    by_contra hne
    refine hm (mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ f.1) ?_))
    rw [hold p f.1 _ (hnew f), if_neg fun he => hne he.symm]
  · rw [hkey, hkey]
    have hlp := (sideOf_eq_iff hbaseM R p p₁).1 hp
    have hlq := (sideOf_eq_iff hbase' R' q q₁).1 hq
    have ho₁ := (sideEquiv_sideOf_eq_iff hbaseM hbase' h.injective π hwalk ho p q).1 hσ
    have ho₂ := (sideEquiv_sideOf_eq_iff hbaseM hbase' h.injective π hwalk ho p₁ q₁).1 hσ₁
    have hiff : (fun e => p.1 (h.edgeMap e)) = q.1 ↔ (fun e => p₁.1 (h.edgeMap e)) = q₁.1 := by
      simp only [funext_iff]
      refine forall_congr' fun e => ?_
      obtain ⟨x, rfl⟩ := M'.edge_surjective e
      rw [h.edgeMap_edge]
      by_cases hx : M'.face x ∈ R'
      · rw [(hlp _ ((hR' x).1 hx)).1 _ rfl, (hlq _ hx).1 _ rfl]
      · simp only [((ho₁ ⟨_, hx⟩).1 x rfl).symm, ((ho₂ ⟨_, hx⟩).1 x rfl).symm]
    obtain ⟨l, i⟩ := p
    obtain ⟨l', j⟩ := q
    obtain ⟨l₁, i₁⟩ := p₁
    obtain ⟨l₁', j₁⟩ := q₁
    by_cases hl : (fun e => l (h.edgeMap e)) = l'
    swap
    · rw [stateBra_labelIncl_of_ne hl, stateBra_labelIncl_of_ne (mt hiff.2 hl), mul_zero, mul_zero]
    obtain rfl : (fun e => l₁ (h.edgeMap e)) = l₁' := hiff.1 hl
    subst hl
    rw [stateBra_labelIncl_self, stateBra_labelIncl_self]
    refine congrArg₂ (· * ·) (congrArg r ((hlp _ h1).1 d rfl)) (Finset.prod_congr rfl fun f' _ => ?_)
    by_cases hx : ι (base' f') = (M.rot⁻¹ * M.flip) d
    · obtain ⟨e, he⟩ := eraseEdgeVertex_frame_congr h ho hd hd' hbase hbase' hbaseM
        (⟨l, i⟩ : StateIndex C M o base) ⟨l₁, i₁⟩
        (fun z hz => (hlp _ (hmem _ hz)).1 z rfl) (hlp _ h1).2 (hlp _ h2).2 hx (B := B)
      have hf' : f' ∈ R' := by
        simpa only [hbase'] using (hR' (base' f')).2 (hmem _ ((hc.new_iff f').2 hx))
      have hBj : B _ (j f') ≫ eqToHom e = B _ (j₁ f') :=
        (frame_comp_eqToHom B e (j f')).trans (congrArg _ (Fin.ext (hlq _ hf').2))
      rw [← he, ← hBj, daggerInner_comp_eqToHom]
    · rw [hold ⟨l, i⟩ f' (j f') hx, hold ⟨l₁, i₁⟩ f' (j₁ f') hx]
      by_cases hf' : f' ∈ R'
      · have hf : M.face (ι (base' f')) ∈ R := (hR' (base' f')).1 (by rwa [hbase'])
        rw [(hlp _ hf).2, (hlq _ hf').2]
      · have e₁ : (i (M.face (ι (base' f')))).1 = (j f').1 := ((ho₁ ⟨f', hf'⟩).2).symm
        have e₂ : (i₁ (M.face (ι (base' f')))).1 = (j₁ f').1 := ((ho₂ ⟨f', hf'⟩).2).symm
        exact (if_pos e₁).trans (if_pos e₂).symm

include hU hB hr hreal in
/-- **Erasing an edge inside one side of a cut keeps the spectrum.** -/
theorem cutSpectrumSum_eraseEdgeNet (hbaseM : ∀ f, M.face (base f) = f)
    (hR : M.face d ∈ R ↔ M.face (M.flip d) ∈ R)
    (hR' : ∀ x, M'.face x ∈ R' ↔ M.face (ι x) ∈ R) (φ' : space ℂ C M' o' base' →ₗ[ℂ] ℂ)
    {f₀ : ℝ → ℝ} (hf₀ : f₀ 0 = 0) :
    cutSpectrumSum B r f₀ hbaseM (φ' ∘ₗ eraseEdgeNet ℂ C h ho hd hd' hbase hbase') R =
      cutSpectrumSum B r f₀ hbase' φ' R' := by
  by_cases h1 : M.face d ∈ R
  · exact cutSpectrumSum_eraseEdgeNet_of_mem hB h ho hd hd' hbase hbase' hU hr hreal hbaseM h1
      (hR.1 h1) hR' φ' hf₀
  · rw [← cutSpectrumSum_compl r hbaseM _ R hf₀, ← cutSpectrumSum_compl r hbase' φ' R' hf₀]
    exact cutSpectrumSum_eraseEdgeNet_of_mem hB h ho hd hd' hbase hbase' hU hr hreal hbaseM h1
      (mt hR.2 h1) (fun x => not_congr (hR' x)) φ' hf₀

end StringNet
