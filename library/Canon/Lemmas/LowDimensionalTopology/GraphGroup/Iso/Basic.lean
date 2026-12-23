/-
Isomorphisms of graphs of groups and of their groups.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphGroup.Iso.Hom

/-!
# Isomorphisms of graphs of groups

An isomorphism of graphs of groups is an isomorphism of the graphs, an isomorphism of each pair
of vertex groups and, for each dart, an element by which the isomorphism at its start is
conjugated to match the subgroups of the darts and the gluings.  The spanning trees play no
part.  The groups of two isomorphic graphs of groups are isomorphic.

## Main definitions

* `LowDimensionalTopology.GraphGroup.Iso`.

## Main results

* `LowDimensionalTopology.GraphGroup.Iso.exists_mulEquiv`.
-/

noncomputable section

namespace LowDimensionalTopology.GraphGroup

universe u

variable {K K' : Type u} [_root_.Group K] [_root_.Group K'] {V V' D D' : Type}

/-- An isomorphism of graphs of groups, with a conjugating element at each dart. It need not match
the spanning trees, which only choose generators of the groups of the graphs: `exists_mulEquiv`. -/
structure Iso (Γ : GraphGroup K V D) (Γ' : GraphGroup K' V' D') where
  /-- The map of the vertices. -/
  vertexEquiv : V ≃ V'
  /-- The map of the darts. -/
  dartEquiv : D ≃ D'
  /-- It keeps starts. -/
  src_eq : ∀ d, Γ'.src (dartEquiv d) = vertexEquiv (Γ.src d)
  /-- It keeps opposites. -/
  rev_eq : ∀ d, Γ'.rev (dartEquiv d) = dartEquiv (Γ.rev d)
  /-- The isomorphism of the groups of a vertex and its image. -/
  grpEquiv : ∀ v, Γ.grp v ≃* Γ'.grp (vertexEquiv v)
  /-- The conjugating element of a dart. -/
  conj : D → K'
  /-- It lies in the group at the start. -/
  conj_mem : ∀ d, conj d ∈ Γ'.grp (vertexEquiv (Γ.src d))
  /-- The conjugated isomorphism matches the subgroups of the darts. -/
  edge_iff : ∀ d (a : Γ.grp (Γ.src d)), (a : K) ∈ Γ.edge d ↔
    (conj d)⁻¹ * (grpEquiv (Γ.src d) a : K') * conj d ∈ Γ'.edge (dartEquiv d)
  /-- It matches the gluings. -/
  tr_eq : ∀ d a (ha : a ∈ Γ.edge d),
    (grpEquiv (Γ.tgt d) ⟨Γ.tr d a, Γ.tr_mem_grp ha⟩ : K') =
      conj (Γ.rev d) * Γ'.tr (dartEquiv d)
        ((conj d)⁻¹ * grpEquiv (Γ.src d) ⟨a, Γ.edge_le d ha⟩ * conj d) * (conj (Γ.rev d))⁻¹

namespace Iso

variable {Γ : GraphGroup K V D} {Γ' : GraphGroup K' V' D'} (I : Iso Γ Γ')

/-- The isomorphism keeps ends. -/
theorem tgt_eq (d : D) : Γ'.tgt (I.dartEquiv d) = I.vertexEquiv (Γ.tgt d) := by
  rw [GraphGroup.tgt, I.rev_eq, I.src_eq]

/-- The conjugating element in the group at its vertex. -/
def conjAt (d : D) : Γ'.grp (I.vertexEquiv (Γ.src d)) := ⟨I.conj d, I.conj_mem d⟩

/-- The value of the isomorphism on a dart, up to elements at its ends that make up for the spanning
trees: the isomorphism of the groups in `exists_mulEquiv` takes `d` to
`P (src d) * dartValue d * (P (tgt d))⁻¹`, and this is `1` on the darts of the tree. -/
def dartValue (d : D) : Γ'.Group :=
  Γ'.vert _ (I.conjAt d) * Γ'.dart (I.dartEquiv d) *
    (Γ'.vert _ (I.conjAt (Γ.rev d)))⁻¹

/-- The values of opposite darts are inverse. -/
theorem dartValue_mul_rev (d : D) : I.dartValue d * I.dartValue (Γ.rev d) = 1 := by
  have e : Γ'.vert _ (I.conjAt (Γ.rev (Γ.rev d))) = Γ'.vert _ (I.conjAt d) :=
    vert_congr (by rw [Γ.rev_rev]) (by simp [conjAt, Γ.rev_rev])
  rw [dartValue, dartValue, e, ← I.rev_eq, Γ'.dart_rev]
  group

/-- The values of the darts respect the gluings. -/
theorem vert_mul_dartValue (d : D) (a : K) (ha : a ∈ Γ.edge d) :
    Γ'.vert _ (I.grpEquiv (Γ.src d) ⟨a, Γ.edge_le d ha⟩) * I.dartValue d =
      I.dartValue d * Γ'.vert _ (I.grpEquiv (Γ.tgt d) ⟨Γ.tr d a, Γ.tr_mem_grp ha⟩) := by
  set f := I.grpEquiv (Γ.src d) ⟨a, Γ.edge_le d ha⟩ with hf
  set b := (I.conj d)⁻¹ * (f : K') * I.conj d with hb
  have hb' : b ∈ Γ'.edge (I.dartEquiv d) := (I.edge_iff d ⟨a, Γ.edge_le d ha⟩).1 ha
  have h1 : Γ'.vert _ f * Γ'.vert _ (I.conjAt d) = Γ'.vert _ (I.conjAt d) *
      Γ'.vert (Γ'.src (I.dartEquiv d)) ⟨b, Γ'.edge_le _ hb'⟩ := by
    rw [← map_mul, vert_congr (I.src_eq d) (b := ⟨b, I.src_eq d ▸ Γ'.edge_le _ hb'⟩) rfl,
      ← map_mul]
    exact congrArg _ (Subtype.ext (by simp [hb, conjAt, mul_assoc]))
  have h2 : Γ'.vert (Γ'.tgt (I.dartEquiv d)) ⟨_, Γ'.tr_mem_grp hb'⟩ *
      (Γ'.vert _ (I.conjAt (Γ.rev d)))⁻¹ = (Γ'.vert _ (I.conjAt (Γ.rev d)))⁻¹ *
      Γ'.vert _ (I.grpEquiv (Γ.tgt d) ⟨Γ.tr d a, Γ.tr_mem_grp ha⟩) := by
    have h3 : Γ'.vert (I.vertexEquiv (Γ.tgt d))
          (I.grpEquiv (Γ.tgt d) ⟨Γ.tr d a, Γ.tr_mem_grp ha⟩) =
        Γ'.vert _ (I.conjAt (Γ.rev d)) *
          Γ'.vert (I.vertexEquiv (Γ.tgt d))
            ⟨_, I.tgt_eq d ▸ Γ'.tr_mem_grp hb'⟩ * (Γ'.vert _ (I.conjAt (Γ.rev d)))⁻¹ := by
      rw [← map_inv]
      erw [← map_mul, ← map_mul]
      exact congrArg _ (Subtype.ext (I.tr_eq d a ha))
    erw [h3]
    rw [vert_congr (I.tgt_eq d) (b := ⟨_, I.tgt_eq d ▸ Γ'.tr_mem_grp hb'⟩) rfl]
    group
  calc Γ'.vert _ f * I.dartValue d
      = Γ'.vert _ f * Γ'.vert _ (I.conjAt d) * Γ'.dart (I.dartEquiv d) *
          (Γ'.vert _ (I.conjAt (Γ.rev d)))⁻¹ := by rw [dartValue]; group
    _ = Γ'.vert _ (I.conjAt d) * (Γ'.vert _ ⟨b, Γ'.edge_le _ hb'⟩ *
          Γ'.dart (I.dartEquiv d)) * (Γ'.vert _ (I.conjAt (Γ.rev d)))⁻¹ := by
        rw [h1]; group
    _ = Γ'.vert _ (I.conjAt d) * Γ'.dart (I.dartEquiv d) *
          (Γ'.vert _ ⟨_, Γ'.tr_mem_grp hb'⟩ *
            (Γ'.vert _ (I.conjAt (Γ.rev d)))⁻¹) := by
        rw [Γ'.vert_mul_dart hb']; group
    _ = _ := by rw [h2, dartValue]; group

/-- **Isomorphic graphs of groups have isomorphic groups.** -/
theorem exists_mulEquiv : ∃ (Φ : Γ.Group ≃* Γ'.Group) (P : V → Γ'.Group),
    P Γ.root = 1 ∧
      (∀ v a, Φ (Γ.vert v a) = P v * Γ'.vert _ (I.grpEquiv v a) * (P v)⁻¹) ∧
      ∀ d, Φ (Γ.dart d) = P (Γ.src d) * I.dartValue d * (P (Γ.tgt d))⁻¹ := by
  obtain ⟨φ, P, hP, hv, hd⟩ := Γ.exists_hom_conj
    (fun v => (Γ'.vert _).comp (I.grpEquiv v).toMonoidHom) I.dartValue
    I.dartValue_mul_rev I.vert_mul_dartValue
  -- the inverse on a vertex group
  let back : ∀ w v', I.vertexEquiv w = v' → Γ'.grp v' →* Γ.Group := fun w v' h =>
    ((Γ.vert w).comp (I.grpEquiv w).symm.toMonoidHom).comp
      (MulEquiv.subgroupCongr (congrArg Γ'.grp h.symm)).toMonoidHom
  let ρ : ∀ v', Γ'.grp v' →* Γ.Group := fun v' =>
    back (I.vertexEquiv.symm v') v' (I.vertexEquiv.apply_symm_apply v')
  have hρ : ∀ v v' (h : I.vertexEquiv v = v') (b : Γ'.grp v'),
      ρ v' b = Γ.vert v ((I.grpEquiv v).symm ⟨b, h ▸ b.2⟩) := by
    rintro v _ rfl b
    have : ∀ w (h : I.vertexEquiv w = I.vertexEquiv v),
        back w _ h b = Γ.vert v ((I.grpEquiv v).symm b) := fun w h => by
      obtain rfl := I.vertexEquiv.injective h
      rfl
    exact this _ (I.vertexEquiv.apply_symm_apply _)
  let c : D → Γ.Group := fun d => ρ _ (I.conjAt d)
  let x : D' → Γ.Group := fun d' => (c (I.dartEquiv.symm d'))⁻¹ *
    Γ.dart (I.dartEquiv.symm d') * c (Γ.rev (I.dartEquiv.symm d'))
  obtain ⟨ψ, Q, -, hv', hd'⟩ := Γ'.exists_hom_conj ρ x (fun d' => by
      obtain ⟨d, rfl⟩ := I.dartEquiv.surjective d'
      simp only [x, I.rev_eq, Equiv.symm_apply_apply, Γ.dart_rev, Γ.rev_rev]
      group)
    (fun d' b hb => by
      obtain ⟨d, rfl⟩ := I.dartEquiv.surjective d'
      simp only [x, Equiv.symm_apply_apply]
      -- the element of the dart subgroup below
      set B : Γ'.grp (I.vertexEquiv (Γ.src d)) :=
        I.conjAt d * ⟨b, I.src_eq d ▸ Γ'.edge_le _ hb⟩ * (I.conjAt d)⁻¹ with hB
      set A := (I.grpEquiv (Γ.src d)).symm B with hA
      have ha : (A : K) ∈ Γ.edge d := by
        rw [I.edge_iff, hA, MulEquiv.apply_symm_apply, hB]
        simpa [conjAt, mul_assoc] using hb
      have e1 : ρ _ ⟨b, Γ'.edge_le _ hb⟩ = (c d)⁻¹ * Γ.vert _ A * c d := by
        rw [hρ (Γ.src d) _ (I.src_eq d).symm]
        simp only [c, hρ (Γ.src d) _ rfl]
        rw [← map_inv, ← map_mul, ← map_mul, hA, hB]
        simp [mul_assoc]
      have e2 : Γ.vert (Γ.tgt d) ⟨Γ.tr d A, Γ.tr_mem_grp ha⟩ = c (Γ.rev d) *
          ρ _ ⟨Γ'.tr (I.dartEquiv d) b, Γ'.tr_mem_grp hb⟩ * (c (Γ.rev d))⁻¹ := by
        rw [hρ (Γ.tgt d) _ (I.tgt_eq d).symm]
        simp only [c, hρ (Γ.src (Γ.rev d)) _ rfl]
        rw [← map_inv]
        erw [← map_mul, ← map_mul]
        refine congrArg _ ?_
        apply (I.grpEquiv (Γ.tgt d)).injective
        erw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
        refine Subtype.ext ?_
        have hAb : (I.conj d)⁻¹ * (I.grpEquiv (Γ.src d) ⟨A, A.2⟩ : K') * I.conj d = b := by
          rw [show I.grpEquiv (Γ.src d) ⟨A, A.2⟩ = B from (I.grpEquiv _).apply_symm_apply B, hB]
          simp [conjAt, mul_assoc]
        exact (I.tr_eq d A ha).trans (by rw [hAb]; rfl)
      calc ρ _ ⟨b, Γ'.edge_le _ hb⟩ * ((c d)⁻¹ * Γ.dart d * c (Γ.rev d))
          = (c d)⁻¹ * (Γ.vert _ A * Γ.dart d) * c (Γ.rev d) := by rw [e1]; group
        _ = _ := by rw [show A = ⟨(A : K), Γ.edge_le d ha⟩ from Subtype.ext rfl,
              Γ.vert_mul_dart ha, e2]; group)
  have hψd : ∀ d, ψ (Γ'.dart (I.dartEquiv d)) = Q (I.vertexEquiv (Γ.src d)) *
      ((c d)⁻¹ * Γ.dart d * c (Γ.rev d)) * (Q (I.vertexEquiv (Γ.tgt d)))⁻¹ := fun d => by
    rw [hd', I.src_eq, I.tgt_eq]
    simp only [x, Equiv.symm_apply_apply]
  have hψv : ∀ v (b : Γ'.grp (I.vertexEquiv v)), ψ (Γ'.vert _ b) =
      Q (I.vertexEquiv v) * Γ.vert v ((I.grpEquiv v).symm b) *
        (Q (I.vertexEquiv v))⁻¹ := fun v b => by
    rw [hv', hρ v _ rfl]
  have hc : ∀ d, ψ (Γ'.vert _ (I.conjAt d)) = Q (I.vertexEquiv (Γ.src d)) * c d *
      (Q (I.vertexEquiv (Γ.src d)))⁻¹ := fun d => by rw [hv']
  have hψφ : Function.Bijective (ψ.comp φ) := by
    refine Γ.bijective_of_conj _ (fun v => ψ (P v) * Q (I.vertexEquiv v)) (fun v a => ?_)
      (fun d => ?_)
    · rw [MonoidHom.comp_apply, hv, map_mul, map_mul, map_inv, MonoidHom.comp_apply, hψv]
      simp only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
      group
    · rw [MonoidHom.comp_apply, hd, dartValue]
      simp only [map_mul, map_inv, hc, hψd]
      simp only [Γ.src_rev]
      group
  have hφψ : Function.Bijective (φ.comp ψ) := by
    refine Γ'.bijective_of_conj _
      (fun v' => φ (Q v') * P (I.vertexEquiv.symm v')) (fun v' b => ?_) (fun d' => ?_)
    · obtain ⟨v, rfl⟩ := I.vertexEquiv.surjective v'
      rw [MonoidHom.comp_apply, hψv, map_mul, map_mul, map_inv, hv, Equiv.symm_apply_apply]
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
      group
    · obtain ⟨d, rfl⟩ := I.dartEquiv.surjective d'
      have hφc : ∀ e, φ (c e) = P (Γ.src e) * Γ'.vert _ (I.conjAt e) * (P (Γ.src e))⁻¹ :=
        fun e => by
          simp only [c, hρ (Γ.src e) _ rfl, hv, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
            MulEquiv.apply_symm_apply]
      rw [MonoidHom.comp_apply, hψd, I.src_eq, I.tgt_eq]
      simp only [map_mul, map_inv, hφc, hd, dartValue, Equiv.symm_apply_apply]
      simp only [Γ.src_rev]
      group
  refine ⟨MulEquiv.ofBijective φ ⟨fun a b e => hψφ.injective (congrArg ψ e), fun g => ?_⟩,
      P, hP, hv, hd⟩
  obtain ⟨h, hh⟩ := hφψ.surjective g
  exact ⟨ψ h, hh⟩

end Iso

end LowDimensionalTopology.GraphGroup
