/-
Faces and arcs of a system counted on the regions of a smaller one.
-/
import Canon.Lemmas.StableMappingClass.Chord.Connected
import Canon.Lemmas.StableMappingClass.Chord.RefineRegion
import Mathlib.Data.Fintype.BigOperators

/-!
# Additivity over the regions of a system

Let `E` contain a system `S` and the boundary, and let `R i` represent the orbits of the regions
of `S`.  The faces of `E` are those of its parts in the pieces `R i`, its arcs are theirs together
with the arcs of `S`, and the boundary circles of the pieces are the faces of `S` with the
boundary.
-/

namespace StableMappingClass.Chord

variable {π P : Type*} [Group π] [MulAction π P] [LinearOrder P]
variable {H : Subgroup π} {Q : Set P} {S E : Set (Sym2 P)} {R R' : Set P}

/-- Sets of points representing the orbits of the regions of a system. -/
structure IsRegionReps (H : Subgroup π) (Q : Set P) (S : Set (Sym2 P)) {ι : Type*}
    (R : ι → Set P) : Prop where
  /-- The representatives are regions. -/
  isRegion : ∀ i, IsRegion Q S (R i)
  /-- Every region is a translate of a representative. -/
  exists_eq : ∀ T, IsRegion Q S T → ∃ i, ∃ g ∈ H, (g • ·) '' R i = T
  /-- Different representatives are not translates of each other. -/
  injective : ∀ i j, ∀ g ∈ H, (g • ·) '' R i = R j → i = j

/-- The regions of a system have finitely many orbits, hence representatives. -/
theorem exists_isRegionReps (hQ : IsSurface H Q) (hS : IsSystem H Q S) :
    ∃ (m : ℕ) (R : Fin m → Set P), IsRegionReps H Q S R := by
  classical
  let T := {T : Set P // IsRegion Q S T}
  let r : Setoid T :=
    ⟨fun T T' => ∃ g ∈ H, (g • ·) '' T.1 = T'.1,
      fun T => ⟨1, H.one_mem, by simp⟩,
      fun {T T'} ⟨g, hg, e⟩ => ⟨g⁻¹, H.inv_mem hg, by rw [← e, Set.image_image]; simp⟩,
      fun {T T' T''} ⟨g, hg, e⟩ ⟨k, hk, e'⟩ => ⟨k * g, H.mul_mem hk hg, by
        rw [← e', ← e, Set.image_image]; simp [mul_smul]⟩⟩
  obtain ⟨F, hF⟩ := hQ.finite_orbits
  let B : Set (Quotient r) := Quotient.mk r '' {T | ∃ y ∈ F, y ∈ Q ∧ y ∈ T.1}
  have hB : B.Finite := by
    refine Set.Finite.image _ (((F.finite_toSet.subset (t := {y | y ∈ F ∧ y ∈ Q})
      fun y hy => hy.1).biUnion fun y hy => ((IsRegion.finite_setOf_mem hQ hS hy.2).preimage
        (f := fun T : T => T.1) Subtype.val_injective.injOn)).subset ?_)
    rintro T ⟨y, hy, hyQ, hyT⟩
    exact Set.mem_biUnion (x := y) ⟨hy, hyQ⟩ ⟨T.2, hyT⟩
  have hall : ∀ q : Quotient r, q ∈ B := by
    intro q
    induction q using Quotient.ind with
    | _ T =>
      obtain ⟨x, hx⟩ := T.2.nonempty hQ
      obtain ⟨g, hg, y, hy, rfl⟩ := hF x (T.2.subset hx)
      have hyQ : y ∈ Q := by simpa using hQ.smul_mem _ (H.inv_mem hg) _ (T.2.subset hx)
      exact ⟨⟨_, T.2.smul hQ.toIsActing hS (H.inv_mem hg)⟩,
        ⟨y, hy, hyQ, ⟨g • y, hx, inv_smul_smul g y⟩⟩,
        Quotient.sound ⟨g, hg, by rw [Set.image_image]; simp⟩⟩
  have := hB.to_subtype
  have : Finite (Quotient r) :=
    Finite.of_injective (β := B) (fun q => ⟨q, hall q⟩) fun a b h => congrArg Subtype.val h
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (Quotient r)
  refine ⟨m, fun i => (e.symm i).out.1, fun i => (e.symm i).out.2, fun T hT => ?_,
    fun i j g hg h => ?_⟩
  · refine ⟨e (Quotient.mk r ⟨T, hT⟩), ?_⟩
    obtain ⟨g, hg, h⟩ := Quotient.mk_out (s := r) (⟨T, hT⟩ : {T : Set P // IsRegion Q S T})
    exact ⟨g, hg, by simpa using h⟩
  · have : (⟦(e.symm i).out⟧ : Quotient r) = ⟦(e.symm j).out⟧ := Quotient.sound ⟨g, hg, h⟩
    simpa using this

section

variable (hQ : IsSurface H Q) (hS : IsSystem H Q S) (hE : IsSystem H Q E) (hB : HasBoundary Q E)
  (hSE : S ⊆ E)

include hQ hS hE hB hSE

/-- The corners of the part of a system in a region are its corners lying in the region. -/
theorem isCorner_piece_iff (hR : IsRegion Q S R) {c : P × P} :
    IsCorner R {e ∈ E | ∀ z ∈ e, z ∈ R} c ↔ CornerIn Q E R c := by
  obtain ⟨x, y⟩ := c
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hx : x ∈ R := h.1.2 x (Sym2.mem_mk_left x y)
    have hy : y ∈ R := h.1.2 y (Sym2.mem_mk_right x y)
    obtain ⟨z, hz, hzxy⟩ : ∃ z ∈ R, Between x z y := by
      by_contra hcon
      push Not at hcon
      exact h.2 ⟨hx, hy, hE.ne x y h.1.1, hcon⟩
    exact cornerIn_of_between hQ hS hE hB hSE hR h.1.1 hx hy hz hzxy
  · refine ⟨⟨h.1.1, fun z hz => ?_⟩, fun hn => ?_⟩
    · rcases Sym2.mem_iff.mp hz with rfl | rfl
      exacts [h.2.1, h.2.2.1]
    · obtain ⟨w, hw⟩ := exists_isBefore hQ.toIsActing hE hB h.1
      exact hn.2.2.2 w (h.2.2.2 w hw) hw.2.2.1

omit hS hSE in
/-- The turn in a region is the turn. -/
theorem turn_piece_iff {c d : P × P} (h : CornerIn Q E R c) :
    Turn {e ∈ E | ∀ z ∈ e, z ∈ R} c d ↔ Turn E c d := by
  obtain ⟨x, y⟩ := c
  obtain ⟨w, hw⟩ := exists_isBefore hQ.toIsActing hE hB h.1
  have hin : ∀ {a}, a ∈ R → ∀ z ∈ s(x, a), z ∈ R := fun ha z hz => by
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    exacts [h.2.1, ha]
  have hp : Turn {e ∈ E | ∀ z ∈ e, z ∈ R} (x, y) (w, x) :=
    ⟨rfl, ⟨hw.1, hin (h.2.2.2 w hw)⟩, ⟨hw.2.1, hin h.2.2.1⟩, hw.2.2.1,
      fun z hz => hw.2.2.2 z hz.1⟩
  have hE' : Turn E (x, y) (w, x) := ⟨rfl, hw⟩
  exact ⟨fun ht => (Turn.right_unique ht hp) ▸ hE', fun ht => (Turn.right_unique ht hE') ▸ hp⟩

variable {ι : Type*} [Fintype ι] {R : ι → Set P} (hR : IsRegionReps H Q S R)

include hR

/-- The faces of a system are those of its parts in the pieces. -/
theorem sum_faceCount :
    ∑ i, faceCount (regionGroup H (R i)) (R i) {e ∈ E | ∀ z ∈ e, z ∈ R i} = faceCount H Q E := by
  classical
  have hA := hQ.toIsActing
  let C : ι → Type _ := fun i => CornerOrbit (regionGroup H (R i)) (R i)
    {e ∈ E | ∀ z ∈ e, z ∈ R i}
  have hiff := fun i c => isCorner_piece_iff hQ hS hE hB hSE (hR.isRegion i) (c := c)
  let Φ : (Σ i, C i) → CornerOrbit H Q E := fun p =>
    Quot.lift (fun c => Quot.mk _ ⟨c.1, ((hiff p.1 c.1).mp c.2).1⟩)
      (fun c d ⟨g, hg, e⟩ => Quot.sound ⟨g, hg.1, e⟩) p.2
  have hΦsurj : Function.Surjective Φ := by
    intro q
    induction q using Quot.ind with
    | mk c =>
      obtain ⟨T, hT, hcT⟩ := exists_cornerIn hQ hS hE hB hSE c.2
      obtain ⟨i, g, hg, rfl⟩ := hR.exists_eq T hT
      have hc' := CornerIn.smul hQ hE hcT (H.inv_mem hg)
      have hid : (fun x => g⁻¹ • x) '' ((fun x => g • x) '' R i) = R i := by
        simp [Set.image_image]
      rw [hid] at hc'
      exact ⟨⟨i, Quot.mk _ ⟨_, (hiff i _).mpr hc'⟩⟩, Quot.sound ⟨g, hg, by simp⟩⟩
  have hΦinj : Function.Injective Φ := by
    rintro ⟨i, p⟩ ⟨j, q⟩ h
    induction p using Quot.ind with
    | mk c => induction q using Quot.ind with
      | mk d =>
        obtain ⟨g, hg, e⟩ := cornerOrbit_mk_eq_iff.mp h
        have h1 := CornerIn.smul hQ hE ((hiff i c.1).mp c.2) hg
        rw [e] at h1
        have hij := CornerIn.unique hQ hE hB ((hR.isRegion i).smul hA hS hg) (hR.isRegion j) h1
          ((hiff j d.1).mp d.2)
        obtain rfl := hR.injective i j g hg hij
        exact congrArg (Sigma.mk i) (Quot.sound ⟨g, IsRegion.mem_regionGroup_of_image_eq hg hij, e⟩)
  let e := Equiv.ofBijective Φ ⟨hΦinj, hΦsurj⟩
  let v : (Σ i, Quot (FaceStep (regionGroup H (R i)) (R i) {e ∈ E | ∀ z ∈ e, z ∈ R i})) →
      Quot (FaceStep H Q E) := fun p =>
    Quot.lift (fun q => Quot.mk _ (Φ ⟨p.1, q⟩)) (by
      rintro _ _ ⟨c, d, rfl, rfl, ht⟩
      exact Quot.sound ⟨⟨c.1, ((hiff p.1 c.1).mp c.2).1⟩, ⟨d.1, ((hiff p.1 d.1).mp d.2).1⟩, rfl,
        rfl, (turn_piece_iff hQ hE hB ((hiff p.1 c.1).mp c.2)).mp ht⟩) p.2
  have hvsurj : Function.Surjective v := by
    intro q
    induction q using Quot.ind with
    | mk c =>
      obtain ⟨⟨i, p⟩, rfl⟩ := hΦsurj c
      exact ⟨⟨i, Quot.mk _ p⟩, rfl⟩
  let u₀ : CornerOrbit H Q E →
      Σ i, Quot (FaceStep (regionGroup H (R i)) (R i) {e ∈ E | ∀ z ∈ e, z ∈ R i}) := fun q =>
    ⟨(e.symm q).1, Quot.mk _ (e.symm q).2⟩
  have hu₀ : ∀ p : Σ i, C i, u₀ (Φ p) = ⟨p.1, Quot.mk _ p.2⟩ := fun p => by
    have h : e.symm (Φ p) = p := e.symm_apply_apply p
    change (⟨(e.symm (Φ p)).1, Quot.mk _ (e.symm (Φ p)).2⟩ :
      Σ i, Quot (FaceStep (regionGroup H (R i)) (R i) {e ∈ E | ∀ z ∈ e, z ∈ R i})) = _
    rw [h]
  have hu : ∀ p q, FaceStep H Q E p q → u₀ p = u₀ q := by
    rintro _ _ ⟨c, d, rfl, rfl, ht⟩
    obtain ⟨⟨i, p⟩, hp⟩ := hΦsurj (Quot.mk _ c)
    induction p using Quot.ind with
    | mk c' =>
      obtain ⟨g, hg, heq⟩ := cornerOrbit_mk_eq_iff.mp hp
      have hc' := (hiff i c'.1).mp c'.2
      have ht' : Turn E c'.1 (g⁻¹ • d.1.1, g⁻¹ • d.1.2) := by
        have := Turn.smul hA hE (H.inv_mem hg) ht
        rwa [← heq, inv_smul_smul, inv_smul_smul] at this
      let d' : {c : P × P // IsCorner (R i) {e ∈ E | ∀ z ∈ e, z ∈ R i} c} :=
        ⟨_, (hiff i _).mpr (CornerIn.turn hQ hS hE hB hSE (hR.isRegion i) hc' ht')⟩
      have hq : Φ ⟨i, Quot.mk _ d'⟩ = Quot.mk _ d :=
        Quot.sound ⟨g, hg, by simp [d']⟩
      rw [← hp, ← hq]
      exact (hu₀ ⟨i, Quot.mk _ c'⟩).trans ((congrArg (Sigma.mk i) (Quot.sound
        ⟨c', d', rfl, rfl, (turn_piece_iff hQ hE hB hc').mpr ht'⟩)).trans
            (hu₀ ⟨i, Quot.mk _ d'⟩).symm)
  have hvinj : Function.Injective v := by
    refine Function.LeftInverse.injective (g := Quot.lift u₀ hu) ?_
    rintro ⟨i, p⟩
    induction p using Quot.ind with
    | mk p => exact hu₀ ⟨i, p⟩
  have hfin : ∀ i, Finite (Quot (FaceStep (regionGroup H (R i)) (R i)
      {e ∈ E | ∀ z ∈ e, z ∈ R i})) := fun i =>
    have := finite_cornerOrbit ((hR.isRegion i).isActing hA)
      ((hR.isRegion i).isSystem_inter hQ hS hE)
    inferInstance
  simp only [faceCount]
  rw [← Nat.card_sigma, Nat.card_congr (Equiv.ofBijective v ⟨hvinj, hvsurj⟩)]

omit hE hB hSE [Fintype ι] in
/-- An essential chord of a part of a system in a region is a new essential chord. -/
theorem isEssential_piece_iff {i : ι} {c : Sym2 P} (hc : c ∈ E) (hcR : ∀ z ∈ c, z ∈ R i) :
    IsEssential (R i) c ↔ IsEssential Q c ∧ c ∉ S := by
  induction c using Sym2.ind with
  | h x y =>
    have hx := hcR x (Sym2.mem_mk_left x y)
    have hy := hcR y (Sym2.mem_mk_right x y)
    refine ⟨fun h => ⟨fun u v e => ?_, fun hS' => ?_⟩, fun h u v e => ?_⟩
    · obtain ⟨z, hz, hb⟩ := h u v e
      exact ⟨z, (hR.isRegion i).subset hz, hb⟩
    · obtain ⟨z, hz, hb⟩ := h x y rfl
      obtain ⟨z', hz', hb'⟩ := h y x Sym2.eq_swap
      exact (hR.isRegion i).unseparated hz hz' _ hS' (crosses_mk.mpr (Or.inl ⟨hb, hb'⟩))
    · obtain ⟨w, hw, hb⟩ := h.1 u v e
      refine (hR.isRegion i).exists_between hQ hS (e ▸ h.2) ?_ ?_ hw hb
      · exact hcR u (e ▸ Sym2.mem_mk_left u v)
      · exact hcR v (e ▸ Sym2.mem_mk_right u v)

omit hB in
/-- The arcs of a system are those of its parts in the pieces and those of the smaller system. -/
theorem sum_arcCount :
    (∑ i, arcCount (regionGroup H (R i)) (R i) {e ∈ E | ∀ z ∈ e, z ∈ R i}) + arcCount H Q S =
      arcCount H Q E := by
  classical
  have hA := hQ.toIsActing
  let hess := fun i c h₁ h₂ => isEssential_piece_iff hQ hS (E := E) hR (i := i) (c := c) h₁ h₂
  let f : (Σ i, ArcOrbit (regionGroup H (R i)) (R i) {e ∈ E | ∀ z ∈ e, z ∈ R i}) ⊕
      ArcOrbit H Q S → ArcOrbit H Q E := Sum.elim
    (fun p => Quot.lift
      (fun c => Quot.mk _ ⟨c.1, c.2.1.1, ((hess p.1 c.1 c.2.1.1 c.2.1.2).mp c.2.2).1⟩)
      (fun c d ⟨g, hg, e⟩ => Quot.sound ⟨g, hg.1, e⟩) p.2)
    (Quot.map (fun c => ⟨c.1, hSE c.2.1, c.2.2⟩) fun _ _ h => h)
  have hsurj : Function.Surjective f := by
    intro q
    induction q using Quot.ind with
    | mk c =>
      obtain ⟨c, hc, hce⟩ := c
      induction c using Sym2.ind with
      | h x y =>
        by_cases hxy : s(x, y) ∈ S
        · exact ⟨Sum.inr (Quot.mk _ ⟨_, hxy, hce⟩), rfl⟩
        have hu : Unseparated S x y := fun d hd => hE.not_crosses d (hSE hd) _ hc
        obtain ⟨T, hT, hsub⟩ := exists_isRegion_superset_of_ne hQ hS (K := {x, y})
          (Set.insert_subset (hE.mem x y hc) (Set.singleton_subset_iff.mpr (hE.mem_right hc)))
          (by
            rintro a (rfl | rfl) b (rfl | rfl)
            exacts [Unseparated.refl S _, hu, hu.symm, Unseparated.refl S _])
          (Set.mem_insert x _) (Set.mem_insert_of_mem _ rfl) (hE.ne x y hc)
        obtain ⟨i, g, hg, rfl⟩ := hR.exists_eq T hT
        obtain ⟨a, ha, rfl⟩ := hsub (Set.mem_insert x _)
        obtain ⟨b, hb, rfl⟩ := hsub (Set.mem_insert_of_mem _ rfl)
        have hab : s(a, b) ∈ E := by simpa using hE.translate_mem g⁻¹ (H.inv_mem hg) _ hc
        have habR : ∀ z ∈ s(a, b), z ∈ R i := fun z hz => by
          rcases Sym2.mem_iff.mp hz with rfl | rfl
          exacts [ha, hb]
        have habS : s(a, b) ∉ S := fun h => hxy (by simpa using hS.translate_mem g hg _ h)
        have habe : IsEssential Q s(a, b) := by
          intro u v e
          obtain ⟨z, hz, hzb⟩ := hce (g • u) (g • v) (by
            rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            exacts [rfl, Sym2.eq_swap])
          refine ⟨g⁻¹ • z, hA.smul_mem _ (H.inv_mem hg) z hz, ?_⟩
          have hu : u ∈ Q ∧ v ∈ Q := by
            have := habR
            rw [e] at this
            exact ⟨(hR.isRegion i).subset (this u (Sym2.mem_mk_left u v)),
              (hR.isRegion i).subset (this v (Sym2.mem_mk_right u v))⟩
          simpa using hA.between_smul _ (H.inv_mem hg) _ (hA.smul_mem g hg u hu.1) _ hz _
            (hA.smul_mem g hg v hu.2) hzb
        exact ⟨Sum.inl ⟨i, Quot.mk _ ⟨_, ⟨hab, habR⟩, (hess i _ hab habR).mpr ⟨habe, habS⟩⟩⟩,
          Quot.sound ⟨g, hg, rfl⟩⟩
  have hmix : ∀ p q, f (Sum.inl p) ≠ f (Sum.inr q) := by
    rintro ⟨i, p⟩ q h
    induction p using Quot.ind with
    | mk c => induction q using Quot.ind with
      | mk d =>
        obtain ⟨g, hg, e⟩ := arcOrbit_mk_eq_iff.mp h
        refine ((hess i c.1 c.2.1.1 c.2.1.2).mp c.2.2).2 ?_
        have := hS.translate_mem g⁻¹ (H.inv_mem hg) _ d.2.1
        rwa [← e, translate_inv_translate] at this
  have hinj : Function.Injective f := by
    rintro (⟨i, p⟩ | p) (⟨j, q⟩ | q) h
    · induction p using Quot.ind with
      | mk c => induction q using Quot.ind with
        | mk d =>
          obtain ⟨g, hg, e⟩ := arcOrbit_mk_eq_iff.mp h
          obtain ⟨c, ⟨hcE, hcR⟩, hce⟩ := c
          obtain ⟨d, ⟨hdE, hdR⟩, hde⟩ := d
          simp only at e
          subst e
          induction c using Sym2.ind with
          | h x y =>
            rw [translate_mk] at hdR
            have hT := (hR.isRegion i).smul hA hS hg
            have hij : (g • ·) '' R i = R j := hT.eq_of_pair (hR.isRegion j)
              (fun e => hE.ne x y hcE (smul_left_cancel g e))
              ⟨x, hcR x (Sym2.mem_mk_left x y), rfl⟩ ⟨y, hcR y (Sym2.mem_mk_right x y), rfl⟩
              (hdR _ (Sym2.mem_mk_left _ _)) (hdR _ (Sym2.mem_mk_right _ _))
              ((hess j _ hdE hdR).mp hde).2
            obtain rfl := hR.injective i j g hg hij
            exact congrArg Sum.inl (congrArg (Sigma.mk i)
              (Quot.sound ⟨g, IsRegion.mem_regionGroup_of_image_eq hg hij, rfl⟩))
    · exact absurd h (hmix _ _)
    · exact absurd h.symm (hmix _ _)
    · induction p using Quot.ind with
      | mk c => induction q using Quot.ind with
        | mk d => exact congrArg Sum.inr (Quot.sound ((arcOrbit_mk_eq_iff (E := E)).mp h))
  have hfin : ∀ i, Finite (ArcOrbit (regionGroup H (R i)) (R i)
      {e ∈ E | ∀ z ∈ e, z ∈ R i}) := fun i =>
    finite_arcOrbit ((hR.isRegion i).isActing hA) ((hR.isRegion i).isSystem_inter hQ hS hE)
  have := finite_arcOrbit hA hS
  simp only [arcCount]
  rw [← Nat.card_sigma, ← Nat.card_sum, Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)]

end

/-- The chords of a system with boundary inside one of its regions are the boundary of the
region. -/
theorem IsRegion.piece_eq_boundaryChords (hQ : IsSurface H Q) (hS : IsSystem H Q S)
    (hB : HasBoundary Q S) (hR : IsRegion Q S R) :
    {e ∈ S | ∀ z ∈ e, z ∈ R} = boundaryChords R := by
  ext c
  induction c using Sym2.ind with
  | h x y =>
    refine ⟨fun ⟨hxy, hin⟩ => ?_, ?_⟩
    · have hx := hin x (Sym2.mem_mk_left x y)
      have hy := hin y (Sym2.mem_mk_right x y)
      by_cases h : ∀ z ∈ R, ¬Between x z y
      · exact ⟨x, y, rfl, hx, hy, hS.ne x y hxy, h⟩
      · push Not at h
        obtain ⟨z, hz, hzb⟩ := h
        refine ⟨y, x, Sym2.eq_swap, hy, hx, (hS.ne x y hxy).symm, fun w hw hwb => ?_⟩
        exact hR.unseparated hz hw _ hxy (crosses_mk.mpr (Or.inl ⟨hzb, hwb⟩))
    · rintro ⟨a, b, e, hn⟩
      rw [e]
      refine ⟨?_, fun z hz => ?_⟩
      · obtain ⟨p, hp, hp'⟩ := hR.exists_next hQ hS hn.1 hn.2.1 (Ne.symm hn.2.2.1)
        obtain rfl := hn.right_unique hp
        rcases hp' with hp' | hp'
        · obtain ⟨q, hq, hqS⟩ := hB.exists_next a (hR.subset hn.1) b (hR.subset hn.2.1)
            (Ne.symm hn.2.2.1)
          exact hp'.right_unique hq ▸ hqS
        · exact hp'
      · rcases Sym2.mem_iff.mp hz with rfl | rfl
        exacts [hn.1, hn.2.1]

/-- The boundary circles of the pieces are the faces of the system with boundary. -/
theorem sum_faceCount_boundaryChords (hQ : IsSurface H Q) (hS : IsSystem H Q S)
    (hB : HasBoundary Q S) {ι : Type*} [Fintype ι] {R : ι → Set P}
    (hR : IsRegionReps H Q S R) :
    ∑ i, faceCount (regionGroup H (R i)) (R i) (boundaryChords (R i)) = faceCount H Q S := by
  rw [← sum_faceCount hQ hS hS hB subset_rfl hR]
  exact Finset.sum_congr rfl fun i _ => by
    rw [(hR.isRegion i).piece_eq_boundaryChords hQ hS hB]

end StableMappingClass.Chord
